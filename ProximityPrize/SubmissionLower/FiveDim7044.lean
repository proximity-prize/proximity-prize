import ProximityPrize.SubmissionLower.FiveCylinder7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Five

open Polynomial MvPolynomial Finset
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE OfDim sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree
  forms_of_counts)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert
  gradedIdeal_degree_le)
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc
  emb45Exp_apply_last emb45Exp_zero emb45Exp_add emb45Exp_single toGeo5 proj54 ext5
  proj54_toGeo5 proj54_X_last proj54_rename ker_proj54 mem_ext5_iff
  lastSlotSet lastSlotSet_finite instFiniteLastSlotSet lastSlotSet_nsmul_finite
  zero_mem_nsmul_lastSlotSet DimLE4 OfDim4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Seed
open scoped BigOperators Pointwise ENat
noncomputable section

local instance dimRing : CommRing Poly5 := inferInstance

def d4 (I : Ideal Poly4) : ℕ := (MvPolynomial.affineHilbertPolynomial I).natDegree
def d5 (P : Ideal Poly5) : ℕ :=
  (MvPolynomial.affineHilbertPolynomial (P.map (pack BaseField))).natDegree

lemma next_dim {T D : Ideal Poly5} (ht : T.IsPrime) {f : Poly5} (hf : f ∉ T)
    (hm : (T ⊔ Ideal.span {f}).IsMinimalPrime D) :
    d5 D + 1 = d5 T := by
  have := ht
  let ψ := (pack BaseField).toRingEquiv.toRingHom
  have hin : Function.Injective ψ := (pack BaseField).injective
  have hsur : Function.Surjective ψ := (pack BaseField).surjective
  have hk : RingHom.ker ψ = ⊥ := by
    ext x
    rw [RingHom.mem_ker,Ideal.mem_bot]
    exact map_eq_zero_iff _ hin
  have ht' : (T.map ψ).IsPrime :=
    Ideal.map_isPrime_of_surjective hsur (by rw [hk]; exact bot_le)
  have hf' : ψ f ∉ T.map ψ := fun h => hf (mem_pack.mp h)
  have hm' : D.map ψ ∈ (T.map ψ ⊔ Ideal.span {ψ f}).minimalPrimes := by
    have he : (T ⊔ Ideal.span {f}).map ψ = T.map ψ ⊔ Ideal.span {ψ f} := by
      rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton]
    rw [← he,Ideal.minimalPrimes_map_of_surjective hsur,hk,sup_bot_eq]
    exact ⟨_,hm,rfl⟩
  exact MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hf' hm'

lemma strict_dim {T D : Ideal Poly5} (ht : T.IsPrime) (hd : D.IsPrime) (hl : T < D) :
    d5 D < d5 T := by
  have := hd
  obtain ⟨f,hfd,hf⟩ := Set.not_subset.mp hl.not_ge
  have hh : T ⊔ Ideal.span {f} ≤ D := sup_le hl.le ((Ideal.span_singleton_le_iff_mem D).mpr hfd)
  obtain ⟨Q,hQ,hqd⟩ := Ideal.exists_minimalPrimes_le hh
  have hle : d5 D ≤ d5 Q :=
    MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le (Ideal.map_mono hqd)
  exact lt_of_le_of_lt hle (Nat.lt_of_succ_le (next_dim ht hf hQ).le)

lemma strict_base {T D : Ideal Poly4} (ht : T.IsPrime) (hd : D.IsPrime) (hl : T < D) :
    d4 D < d4 T := by
  have := hd
  have := ht
  obtain ⟨f,hfd,hf⟩ := Set.not_subset.mp hl.not_ge
  have hh : T ⊔ Ideal.span {f} ≤ D := sup_le hl.le ((Ideal.span_singleton_le_iff_mem D).mpr hfd)
  obtain ⟨Q,hQ,hqd⟩ := Ideal.exists_minimalPrimes_le hh
  have hle : d4 D ≤ d4 Q := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hqd
  exact lt_of_le_of_lt hle (Nat.lt_of_succ_le
    (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hf hQ).le)

def locus (z : Poly4) (S : Ideal Poly4) : Ideal Poly5 := S.comap (Polynomial.evalRingHom z)

def graph (z : Poly4) : Poly5 := Polynomial.X - Polynomial.C z

lemma mem_locus {z : Poly4} {S : Ideal Poly4} {f : Poly5} :
    f ∈ locus z S ↔ Polynomial.eval z f ∈ S := Iff.rfl

lemma locus_comap (z : Poly4) (S : Ideal Poly4) :
    (locus z S).comap Polynomial.C = S := by
  ext f
  rw [Ideal.mem_comap,mem_locus,Polynomial.eval_C]

lemma graph_mem (z : Poly4) (S : Ideal Poly4) : graph z ∈ locus z S := by
  rw [graph,mem_locus,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self]
  exact S.zero_mem

lemma locus_prime {S : Ideal Poly4} (hs : S.IsPrime) (z : Poly4) : (locus z S).IsPrime :=
  Ideal.IsPrime.comap _ (hK := hs)

lemma locus_eq (z : Poly4) (S : Ideal Poly4) :
    locus z S = S.map Polynomial.C ⊔ Ideal.span {graph z} := by
  apply le_antisymm
  · intro f hf
    have h : f - Polynomial.C (Polynomial.eval z f) ∈ Ideal.span {graph z} :=
      Ideal.mem_span_singleton.mpr Polynomial.X_sub_C_dvd_sub_C_eval
    exact ((S.map Polynomial.C ⊔ Ideal.span {graph z} : Ideal Poly5).sub_mem_iff_left
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mem_locus.mp hf)))).mp (Ideal.mem_sup_right h)
  · exact sup_le (Ideal.map_le_iff_le_comap.mpr (locus_comap z S).ge)
      ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem z S))

lemma on_graph {z : Poly4} {D : Ideal Poly5} (hg : graph z ∈ D) :
    D = locus z (D.comap Polynomial.C) := by
  ext f
  rw [mem_locus,Ideal.mem_comap]
  have h : f - Polynomial.C (Polynomial.eval z f) ∈ D :=
    D.mem_of_dvd Polynomial.X_sub_C_dvd_sub_C_eval hg
  exact ⟨fun hf => (D.sub_mem_iff_right hf).mp h,fun hf => (D.sub_mem_iff_left hf).mp h⟩


lemma locus_dim (z : Poly4) (S : Ideal Poly4) : d5 (locus z S) = d4 S := by
  let E : Poly5 →ₐ[BaseField] Poly4 :=
    Polynomial.eval₂AlgHom (AlgHom.id BaseField Poly4) z (fun _ => Commute.all _ _)
  let φ := ((Ideal.Quotient.mkₐ BaseField S).comp E).comp (pack BaseField).symm.toAlgHom
  have he (f : Poly5) : φ (pack BaseField f) = Ideal.Quotient.mk S (Polynomial.eval z f) := by
    simp only [φ,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]
    rfl
  have hk : (locus z S).map (pack BaseField) = RingHom.ker φ := by
    ext p
    obtain ⟨u,rfl⟩ := (pack BaseField).surjective p
    rw [mem_pack,mem_locus,RingHom.mem_ker,he,Ideal.Quotient.eq_zero_iff_mem]
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨pack BaseField (Polynomial.C x),?_⟩
    rw [he,Polynomial.eval_C]
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  unfold d5 d4
  rw [hk]
  exact le_antisymm
    (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective e.toAlgHom e.injective)
    (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective e.symm.toAlgHom e.symm.injective)

lemma dim_cylinder {S : Ideal Poly4} (hs : S.IsPrime) :
    d5 (S.map Polynomial.C) = d4 S + 1 := by
  have hp := locus_prime hs 0
  have hmin : (S.map Polynomial.C ⊔ Ideal.span {graph 0}).IsMinimalPrime (locus 0 S) := by
    rw [← locus_eq]
    exact ⟨⟨hp,le_rfl⟩,fun _ h _ => h.2⟩
  have hg : graph 0 ∉ S.map Polynomial.C := by
    intro hm
    have hh := Ideal.mem_map_C_iff.mp hm 1
    simp [graph] at hh
    exact hs.one_notMem hh
  rw [← next_dim (cylinder_prime hs) hg hmin,locus_dim]

lemma graph_misses {S : Ideal Poly4} {T : Ideal Poly5} {z : Poly4} {F : Poly5}
    (ht : T.comap Polynomial.C = S) (hf : F ∈ T) (he : Polynomial.eval z F ∉ S) :
    graph z ∉ T := by
  intro hg
  have hh := (mem_locus.mp ((on_graph hg) ▸ hf : F ∈ locus z (T.comap Polynomial.C)))
  exact he (ht ▸ hh)

lemma base_min {S U : Ideal Poly4} (hs : S.IsPrime) (hu : U.IsPrime) (hle : S ≤ U)
    {f : Poly4} (hf : f ∉ S) (hfu : f ∈ U) (hd : d4 U + 1 = d4 S) :
    (S ⊔ Ideal.span {f}).IsMinimalPrime U := by
  have := hs
  have := hu
  refine ⟨⟨hu,sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hfu)⟩,fun Q hq hqu => ?_⟩
  have hsq : S < Q := lt_of_le_not_ge (le_sup_left.trans hq.2)
    (fun h => hf (h (hq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))))
  by_contra hn
  have h1 := strict_base hs hq.1 hsq
  have h2 := strict_base hq.1 hu (lt_of_le_not_ge hqu hn)
  omega


end
end Koala7044.Five
