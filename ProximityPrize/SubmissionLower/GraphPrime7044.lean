import ProximityPrize.SubmissionLower.GraphIdeal7044

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Graph

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators Pointwise

noncomputable section

lemma free_agree {E : Type} [CommRing E] (π ρ : Poly4 →+* E)
    (hc : ∀ a, π (MvPolynomial.C a) = ρ (MvPolynomial.C a))
    (hx : ∀ i, i ≠ 3 → π (MvPolynomial.X i) = ρ (MvPolynomial.X i))
    {f : Poly4} (hf : IsZFree f) : π f = ρ f := by
  rw [← f.support_sum_monomial_coeff,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.monomial_eq,map_mul,map_mul,hc,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_four, hf _ hm,pow_zero,mul_one]
  simp only [map_mul,map_pow,hx 0 (by decide),hx 1 (by decide),hx 2 (by decide)]

lemma lift_prime {R : Poly4} (hR : IsZFree R) (A : Ideal Poly4) [A.IsPrime]
    (ha : R ∈ A) (hs : S R ∉ A) :
    ∃ T : Ideal Poly4, T.IsPrime ∧ entry R ≤ T ∧ S R ∉ T ∧
      ∀ f : Poly4, IsZFree f → (f ∈ T ↔ f ∈ A) := by
  let E := FractionRing (Poly4 ⧸ A)
  let ρ : Poly4 →+* E := ((IsScalarTower.toAlgHom BaseField (Poly4 ⧸ A) E).comp
    (Ideal.Quotient.mkₐ BaseField A)).toRingHom
  have hrho : ∀ f : Poly4, ρ f = 0 ↔ f ∈ A := by
    intro f
    constructor
    · intro h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (Poly4 ⧸ A) (FractionRing (Poly4 ⧸ A))
        (h0.trans (map_zero _).symm))
    · intro hf
      dsimp only [ρ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  let u := ρ (B R) / ρ (S R)
  let π : Poly4 →+* E := MvPolynomial.eval₂Hom (ρ.comp MvPolynomial.C)
    ![ρ (MvPolynomial.X 0),ρ (MvPolynomial.X 1),ρ (MvPolynomial.X 2),u]
  have hπ : ∀ {f}, IsZFree f → π f = ρ f := by
    apply free_agree
    · intro a; simp [π]
    · intro i hi; fin_cases i <;> simp_all only [Fin.reduceFinMk, ne_eq, not_true_eq_false]
      all_goals simp [π]
  have hz : ρ (S R) ≠ 0 := fun h => hs ((hrho _).mp h)
  have hw : π (S R) ≠ 0 := by rw [hπ (isZFree_sepH 2 hR)]; exact hz
  have hsub : entry R ≤ RingHom.ker π := by
    rw [entry,Ideal.span_le]
    rintro _ (rfl|rfl)
    · apply RingHom.mem_ker.mpr
      rw [hπ hR,hrho]
      exact ha
    · apply RingHom.mem_ker.mpr
      have hb : IsZFree (B R) := isZFree_numH 2 hR 1
      rw [rel,map_sub,map_mul,hπ hb,hπ (isZFree_sepH 2 hR),
          show π G = u by simp [π,G],sub_eq_zero]
      exact mul_div_cancel₀ _ hz
  exact ⟨RingHom.ker π,RingHom.ker_isPrime _,hsub,fun h => hw (RingHom.mem_ker.mp h),
    fun f hf => (RingHom.mem_ker).trans ((hπ hf).symm ▸ hrho f)⟩

lemma active_le {R : Poly4} {I : Ideal Poly4} (hp : I.IsPrime) (hh : S R ∉ I)
    (hi : entry R ≤ I) : active R ≤ I := by
  rintro f ⟨n,hn⟩
  exact (hp.mem_or_mem (hi hn)).resolve_left (fun h => hh (hp.mem_of_pow_mem n h))

lemma graph_le {R : Poly4} (hR : IsZFree R) {T C : Ideal Poly4}
    (ht : entry R ≤ T) (hc : entry R ≤ C) (hp : C.IsPrime) (hs : S R ∉ C)
    (hfree : ∀ q : Poly4, IsZFree q → q ∈ T → q ∈ C) : T ≤ C := by
  intro f hf
  obtain ⟨d,q,hq,hd⟩ := clear_G hR f
  have hh := Ideal.mem_of_dvd (entry R) hd (contains_rel R)
  have hqT : q ∈ T := by
    have h := Ideal.sub_mem T (Ideal.mul_mem_left T (S R ^ d) hf) (ht hh)
    rwa [sub_sub_cancel] at h
  have h := Ideal.add_mem C (hc hh) (hfree q hq hqT)
  rw [sub_add_cancel] at h
  exact (hp.mem_or_mem h).resolve_left (fun e => hs (hp.mem_of_pow_mem d e))

lemma proper_image {R : Poly4} (hirr : Irreducible R) (hR : IsZFree R)
    (hs : S R ∉ staticSurfaceIdeal R) :
    (active R).IsPrime ∧ S R ∉ active R ∧
      ∀ f : Poly4, IsZFree f → (f ∈ active R ↔ f ∈ staticSurfaceIdeal R) := by
  let : (staticSurfaceIdeal R).IsPrime := (staticSurfaceIdeal_isPrime_and_dim hirr hR).1
  obtain ⟨T,hT,ht,hsT,hfree⟩ := lift_prime hR (staticSurfaceIdeal R) (Ideal.subset_span (Set.mem_insert _ _)) hs
  have he : active R = T := by
    apply le_antisymm (active_le hT hsT ht)
    intro f hf
    obtain ⟨d,q,hq,hd⟩ := clear_G hR f
    have hh := Ideal.mem_of_dvd (entry R) hd (contains_rel R)
    have hqT : q ∈ T := by
      have h := Ideal.sub_mem T (Ideal.mul_mem_left T (S R ^ d) hf) (ht hh)
      rwa [sub_sub_cancel] at h
    have hqR := (zpart hR hq).mp ((hfree q hq).mp hqT)
    refine ⟨d,?_⟩
    have h := Ideal.add_mem (entry R) hh (Ideal.mem_of_dvd (entry R) hqR (contains_R R))
    rwa [sub_add_cancel] at h
  rw [he]
  exact ⟨hT,hsT,hfree⟩

lemma active_min {R : Poly4} (hp : (active R).IsPrime) (hs : S R ∉ active R) :
    (entry R).IsMinimalPrime (active R) :=
  ⟨⟨hp,inside R⟩,fun _ h hle => active_le h.1 (fun hm => hs (hle hm)) h.2⟩

end
end Koala7044.Graph
