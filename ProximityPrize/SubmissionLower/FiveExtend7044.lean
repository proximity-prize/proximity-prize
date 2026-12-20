import ProximityPrize.SubmissionLower.FiveBase7044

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

private noncomputable def basisCoord {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) : MvPolynomial (Fin 5) GeoField →ₗ[BaseField] Jets5 where
  toFun p := ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (p.coeff m) α)
  map_add' p q := by
    classical
    ext m
    have hc : ∀ r : MvPolynomial (Fin 5) GeoField,
        (∑ k ∈ r.support, MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m =
          b.repr (r.coeff m) α := by
      intro r
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]
    have hadd_pq : (p + q).coeff m = p.coeff m + q.coeff m := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    change (∑ k ∈ (p + q).support, MvPolynomial.monomial k (b.repr ((p + q).coeff k) α)).coeff m =
      ((∑ k ∈ p.support, MvPolynomial.monomial k (b.repr (p.coeff k) α)) +
        ∑ k ∈ q.support, MvPolynomial.monomial k (b.repr (q.coeff k) α)).coeff m
    rw [hc (p + q), hadd_pq, map_add, Finsupp.add_apply, ← hc p, ← hc q, ← Finsupp.add_apply,
      ← AddMonoidAlgebra.coeff_add]
  map_smul' c p := by
    classical
    ext m
    have hc : ∀ r : MvPolynomial (Fin 5) GeoField,
        (∑ k ∈ r.support, MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m =
          b.repr (r.coeff m) α := by
      intro r
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]
    change (∑ k ∈ (c • p).support, MvPolynomial.monomial k (b.repr ((c • p).coeff k) α)).coeff m =
      (c • ∑ k ∈ p.support, MvPolynomial.monomial k (b.repr (p.coeff k) α)).coeff m
    rw [hc (c • p), MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, hc p, map_smul,
      Finsupp.smul_apply]

private lemma basisCoord_coeff {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : MvPolynomial (Fin 5) GeoField) (m : Fin 5 →₀ ℕ) :
    (basisCoord b α p).coeff m = b.repr (p.coeff m) α := by
  classical
  simp only [basisCoord, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]

private lemma basisCoord_mul_map {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : MvPolynomial (Fin 5) GeoField) (a : Jets5) :
    basisCoord b α (p * MvPolynomial.map (algebraMap BaseField GeoField) a) =
      basisCoord b α p * a := by
  classical
  ext m
  rw [basisCoord_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [MvPolynomial.coeff_map, mul_comm (p.coeff xy.1), ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm, basisCoord_coeff]

private lemma basisCoord_reconstruct {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (p : MvPolynomial (Fin 5) GeoField) :
    ∃ S : Finset ιB,
      p = ∑ α ∈ S, MvPolynomial.C (b α) *
        MvPolynomial.map (algebraMap BaseField GeoField) (basisCoord b α p) := by
  classical
  let S : Finset ιB := p.support.biUnion fun m => (b.repr (p.coeff m)).support
  refine ⟨S, ?_⟩
  ext m
  rw [MvPolynomial.coeff_sum]
  have hsum : ∑ α ∈ S, (MvPolynomial.C (b α) *
      MvPolynomial.map (algebraMap BaseField GeoField) (basisCoord b α p)).coeff m =
      ∑ α ∈ S, (b.repr (p.coeff m) α) • b α := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, basisCoord_coeff,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  by_cases hm : m ∈ p.support
  · have hsub : (b.repr (p.coeff m)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun m => (b.repr (p.coeff m)).support) hm
    rw [← Finset.sum_subset hsub (fun α _ hα => by
      rw [Finsupp.notMem_support_iff.mp hα, zero_smul])]
    have hrep := b.linearCombination_repr (p.coeff m)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    exact hrep.symm
  · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [h0, map_zero]
    simp

theorem mem_map_iff_basisCoord {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (I : Ideal Jets5) (p : MvPolynomial (Fin 5) GeoField) :
    p ∈ I.map (MvPolynomial.map (algebraMap BaseField GeoField)) ↔
      ∀ α, basisCoord b α p ∈ I := by
  let ι := algebraMap BaseField GeoField
  let Jb : Ideal (MvPolynomial (Fin 5) GeoField) :=
    { carrier := {q | ∀ α, basisCoord b α q ∈ I}
      add_mem' := fun {x y} hx hy α => by rw [map_add]; exact I.add_mem (hx α) (hy α)
      zero_mem' := fun α => by simp [map_zero]
      smul_mem' := fun g {x} hx α => by
        obtain ⟨S, hS⟩ := basisCoord_reconstruct b x
        have hmul : g * x = ∑ β ∈ S, (g * MvPolynomial.C (b β)) *
            MvPolynomial.map ι (basisCoord b β x) := by
          conv_lhs => rw [hS]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
        change basisCoord b α (g * x) ∈ I
        rw [hmul, map_sum]
        refine I.sum_mem fun β _ => ?_
        rw [basisCoord_mul_map]
        exact I.mul_mem_left _ (hx β) }
  constructor
  · intro hp
    have hle : I.map (MvPolynomial.map ι) ≤ Jb := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf α
      have h1 := basisCoord_mul_map b α 1 f
      rw [one_mul] at h1
      change basisCoord b α (MvPolynomial.map ι f) ∈ I
      rw [h1]
      exact I.mul_mem_left _ hf
    exact hle hp
  · intro hα
    obtain ⟨S, hS⟩ := basisCoord_reconstruct b p
    rw [hS]
    refine Ideal.sum_mem _ fun α _ => ?_
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hα α))


lemma send_colon {I J : Ideal Jets5} {a : Jets5}
    (ha : ∀ x, x * a ∈ I ↔ x ∈ J) :
    ∀ x : GeoJets5, x * send a ∈ I.map send ↔ x ∈ J.map send := by
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  intro x
  unfold send
  rw [mem_map_iff_basisCoord b, mem_map_iff_basisCoord b]
  refine forall_congr' fun α => ?_
  rw [basisCoord_mul_map, ha]

lemma mem_pack {K : Type*} [Field K] {p : Polynomial (MvPolynomial (Fin 4) K)}
    {I : Ideal (Polynomial (MvPolynomial (Fin 4) K))} :
    pack K p ∈ I.map (pack K) ↔ p ∈ I := by
  rw [Ideal.mem_map_of_equiv]
  exact ⟨fun ⟨_,h,e⟩ => (pack K).injective e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem geo_colon {J Q : Ideal Poly5} {a : Poly5} (ha : ∀ x : Poly5, x * a ∈ J ↔ x ∈ Q) :
    ∀ x : GeoJets5, x * up a ∈ geo J ↔ x ∈ geo Q := by
  rw [geo_eq,geo_eq]
  refine send_colon (a := pack BaseField a) ?_
  intro x
  obtain ⟨y,rfl⟩ := (pack BaseField).surjective x
  rw [← map_mul,mem_pack,mem_pack,ha]

theorem geo_isLeftRegular {P : Ideal Poly5} {D : Poly5}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    IsLeftRegular (Ideal.Quotient.mk (geo P) (up D)) := by
  have ha : ∀ x : Poly5, x * D ∈ P ↔ x ∈ P := by
    intro x
    constructor
    · intro h
      have h0 : Ideal.Quotient.mk P D * Ideal.Quotient.mk P x = 0 := by
        rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact h
      have hmul : Ideal.Quotient.mk P D * Ideal.Quotient.mk P x =
          Ideal.Quotient.mk P D * 0 := h0.trans (mul_zero (Ideal.Quotient.mk P D)).symm
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hreg hmul)
    · intro hx; exact P.mul_mem_right D hx
  intro y1 y2 hy
  obtain ⟨x1, rfl⟩ := Ideal.Quotient.mk_surjective y1
  obtain ⟨x2, rfl⟩ := Ideal.Quotient.mk_surjective y2
  have hsub : (x1 - x2) * up D ∈ geo P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_comm]
    change Ideal.Quotient.mk (geo P) (up D) *
        (Ideal.Quotient.mk (geo P) x1 - Ideal.Quotient.mk (geo P) x2) = 0
    rw [mul_sub, sub_eq_zero]
    exact hy
  have hmem := (geo_colon ha (x1 - x2)).mp hsub
  exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

theorem geo_sup_span (P : Ideal Poly5) (D : Poly5) :
    geo (P ⊔ Ideal.span {D}) = sectionIdeal (geo P) (up D) := by
  unfold geo sectionIdeal
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]


def Bound (P : Ideal Poly5) (d : ℕ) : Prop := DimLE (geo P) d

theorem Bound.mono {P Q : Ideal Poly5} {d : ℕ} (h : P ≤ Q) (hP : Bound P d) : Bound Q d :=
  K1_13_6_2_4_2.dim_mono (Ideal.map_mono h) hP

theorem after_section {P : Ideal Poly5} {D : Poly5} {d : ℕ}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) (hd : Bound P (d + 1)) :
    Bound (P ⊔ Ideal.span {D}) d := by
  unfold Bound
  rw [geo_sup_span]
  exact dim_le_after_section (geo_isLeftRegular hreg) hd

end
end Koala7044.Five
