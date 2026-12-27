-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.SliceParameterRing
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
namespace K1_14_2_4_3
noncomputable section
open K1_14 K1_14_2_4 MvPolynomial
abbrev extendedIdeal {n : ℕ} (J : Ideal (SourceRing n)) : Ideal (SliceAmbient n) :=
  J.map (MvPolynomial.map (algebraMap FX (SliceField n)))
abbrev ExtendedRing {n : ℕ} (J : Ideal (SourceRing n)) :=
  SliceAmbient n ⧸ extendedIdeal J
abbrev box {n : ℕ} (J : Ideal (SourceRing n)) (u v : ℕ) :
    Submodule (SliceField n) (ExtendedRing J) :=
  quotientBidegreeLE (extendedIdeal J) u v
abbrev cutClass {n : ℕ} (J : Ideal (SourceRing n)) (q : SliceAmbient n) :
    ExtendedRing J :=
  Ideal.Quotient.mk (extendedIdeal J) q
def BoundaryRegular {n : ℕ} (J : Ideal (SourceRing n)) (q : SliceAmbient n)
    (du dv : ℕ) : Prop :=
  ∃ N : ℕ, ∀ u v : ℕ, N ≤ u → N ≤ v →
    (∀ x ∈ box J (u + 1) v, cutClass J q * x ∈ box J (u + du) (v + dv) → x ∈ box J u v) ∧
    (∀ x ∈ box J u (v + 1), cutClass J q * x ∈ box J (u + du) (v + dv) → x ∈ box J u v)
end
end K1_14_2_4_3
end
section
namespace K1_14_2_4
noncomputable section
open K1 K1_14 K1_14_2 Polynomial MvPolynomial Finset
open scoped BigOperators
def c3 : Prop :=
  ∀ (n a b Dparam Dy : ℕ), 0 < a → 0 < b →
    ∀ J : Ideal (SourceRing n), J.IsPrime →
      (affineHilbertPolynomial J).natDegree = 1 → SliceBounds J Dparam Dy →
      affineDegree (linearIdeal a b J) ≤ ((b * Dparam + a * Dy : ℕ) : ℚ)
theorem proper_section_card {σ : Type} [Finite σ]
    {P : Ideal (MvPolynomial σ FX)} [P.IsPrime]
    (B : Finset K) (point : K → σ → FX) (hinj : Set.InjOn point (B : Set K))
    {q : MvPolynomial σ FX} (hq : q ∉ P) (hlinear : q.totalDegree ≤ 1)
    (hpoints : ∀ γ ∈ B, point γ ∈ zeroLocus FX (P ⊔ Ideal.span {q}))
    {D : ℕ} (hdim : (affineHilbertPolynomial P).natDegree ≤ 1)
    (hdeg : (affineHilbertPolynomial P).natDegree = 1 → affineDegree P ≤ (D : ℚ)) :
    B.card ≤ D := by
  classical
  let comps := (P ⊔ Ideal.span {q}).minimalPrimesFinset
  let slice (Q : Ideal (MvPolynomial σ FX)) := B.filter fun γ => point γ ∈ zeroLocus FX Q
  have cover (γ : K) (hγ : γ ∈ B) : ∃ Q ∈ comps, γ ∈ slice Q := by
    obtain ⟨Q, hQ, hγQ⟩ :=
      exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ (hpoints γ hγ) (by simp)
    exact ⟨Q, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,
      mem_filter.mpr ⟨hγ, hγQ⟩⟩
  have dim (Q : Ideal (MvPolynomial σ FX)) (hQ : Q ∈ comps) :
      (affineHilbertPolynomial Q).natDegree + 1 = (affineHilbertPolynomial P).natDegree :=
    principalCut_natDegree_affineHilbertPolynomial_add_one hq (Ideal.mem_minimalPrimesFinset.mp hQ)
  by_cases hcurve : (affineHilbertPolynomial P).natDegree = 1
  · have local_count (Q : Ideal (MvPolynomial σ FX)) (hQ : Q ∈ comps) :
        ((slice Q).card : ℚ) ≤ affineDegree Q := by
      obtain ⟨hfinite, hn⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := FX) Q
        (by have := dim Q hQ; omega)
      let im := (slice Q).image point
      have hsub : (im : Set _) ⊆ zeroLocus FX Q := by
        intro x hx
        obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hγ).2
      have h := Set.ncard_le_ncard hsub hfinite
      rw [Set.ncard_coe_finset, card_image_of_injOn (hinj.mono (filter_subset _ _))] at h
      exact (Nat.cast_le.mpr h).trans hn
    have hsum : B.card ≤ ∑ Q ∈ comps, (slice Q).card :=
      (card_le_card fun γ hγ => mem_biUnion.mpr (cover γ hγ)).trans card_biUnion_le
    have hsumQ : (B.card : ℚ) ≤ ∑ Q ∈ comps, ((slice Q).card : ℚ) := by exact_mod_cast hsum
    have hbudget : (∑ Q ∈ comps, affineDegree Q) ≤ affineDegree P := by
      simpa only [comps, Nat.cast_one, one_mul] using
        principalCut_sum_affineDegree_minimalPrimes_le hq hlinear
    exact_mod_cast hsumQ.trans ((sum_le_sum local_count).trans (hbudget.trans (hdeg hcurve)))
  · have hB : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      obtain ⟨Q, hQ, _⟩ := cover γ hγ
      have := dim Q hQ
      omega
    simp [hB]
end
end K1_14_2_4
end
end
