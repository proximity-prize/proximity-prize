import ProximityPrize.SubmissionLower.Layer89Length
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 K1_14_2_2_4_5
open scoped BigOperators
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
private theorem pass : ∀ (F : Type) [Field F] (φ : Ambient →+* Plane F) (k : Fin 4),
    SectionChart F φ k →
    ∀ (P Q : Jet) (S : Finset (Ideal Ambient)) (d : Ideal Ambient → ℕ),
      Module.Finite F (PlaneSection φ (RowIdeal P Q)) → (∀I∈S,0<d I) →
      (∀ I ∈ S, ∃ hI : Active I,
        sectionDegree I k ≠ 0 → (d I : ℕ∞) ≤ localLength P Q I hI.prime) →
      (∑ I∈S,d I *sectionDegree I k) ≤ Module.finrank F (PlaneSection φ (RowIdeal P Q)):=by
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
  rw [Finset.sum_attach T (fun I => (d I:ℕ∞) * (sectionDegree I k:ℕ∞))] at hsum
  simp only [← Nat.cast_mul, ← Nat.cast_sum] at hsum
  apply ENat.natCast_le_natCast.mp at hsum
  refine le_trans (le_of_eq ?_) hsum
  dsimp only [T]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun I _=> by by_cases h:sectionDegree I k=0 <;>simp [h]

private theorem map_rowIdeal {F : Type} [Field F] (φ : Ambient →+* Plane F) (P Q : Jet) :
    (RowIdeal P Q).map φ = Ideal.span {φ (toJet P), φ (toJet Q)} := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]

theorem sections {P Q:Jet} {s t:Shape} (S:Finset (Ideal Ambient)) (k:Fin 4)
    (d : Ideal Ambient → ℕ) (hrel:IsRelPrime (toJet P) (toJet Q))
    (hs:s.J≤s.B) (ht:t.J≤t.B) (hP:RowCaps P s) (hQ:RowCaps Q t)
    (hd:∀I∈S,0<d I)
    (hlocal:∀ I ∈ S, ∃ hI : Active I,sectionDegree I k ≠ 0 → (d I:ℕ∞) ≤ localLength P Q I hI.prime):
    (∑ I∈S,d I*sectionDegree I k) ≤ pairCap s t k := by
  have h2:=K1_14_2_2_4_5_2.proof
  have h3:=K1_14_2_2_4_5_3.proof
  have h4:=K1_14_2_2_4_5_4.proof
  have h5:=K1_14_2_2_4_5_5.proof
  have apply_cap {F : Type} [Field F] (φ : Ambient →+* Plane F) (k : Fin 4)
      (chart : SectionChart F φ k)
      (cap : Module.Finite F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ∧
        Module.finrank F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ≤ pairCap s t k)
      (hlocal : ∀ I ∈ S, ∃ hI : Active I,
        sectionDegree I k ≠ 0 → (d I : ℕ∞) ≤ localLength P Q I hI.prime) :
      (∑ I∈S,d I*sectionDegree I k) ≤ pairCap s t k := by
    obtain ⟨hfinite, hdim⟩ := cap
    have hmap := map_rowIdeal φ P Q
    have hfinite' : Module.Finite F (PlaneSection φ (RowIdeal P Q)) := by
      change Module.Finite F (Plane F ⧸ (RowIdeal P Q).map φ)
      rwa [hmap]
    refine (pass F φ k chart P Q S d hfinite' hd hlocal).trans ?_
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


end Layer89
end
