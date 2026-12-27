-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart164
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Koala7000.Bezout3Cap
open Polynomial MvPolynomial Finset
open K1 (K)
open K1_14 (L liftPoly)
open K1_13_6 (GenericField GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree forms_of_counts line line_eval squarefree_degree)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert gradedIdeal_degree_le line_of_diagonal_agreement)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z Support3Cap Support3Cap3)
open scoped BigOperators Pointwise
noncomputable local instance : CommRing Poly4 := inferInstance
noncomputable section
private lemma mapDomain_castSucc_apply (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    Finsupp.mapDomain Fin.castSucc m i.castSucc = m i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hi : i ∈ m.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Finsupp.single_eq_of_ne (fun h => hji (Fin.castSucc_injective 4 h).symm)
    · intro hnot; exact (hnot hi).elim
  · have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [h0]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact Finsupp.single_eq_of_ne (fun h => hji (Fin.castSucc_injective 4 h).symm)
def emb45Exp : (Fin 4 →₀ ℕ) ↪ Exponent where
  toFun m := Finsupp.mapDomain Fin.castSucc m
  inj' := by
    intro a b h
    ext i
    have hi := congrArg (fun f : Exponent => f i.castSucc) h
    simpa only [mapDomain_castSucc_apply] using hi
lemma emb45Exp_apply_castSucc (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    emb45Exp m i.castSucc = m i :=
  mapDomain_castSucc_apply m i
lemma emb45Exp_apply_last (m : Fin 4 →₀ ℕ) : emb45Exp m 4 = 0 := by
  change Finsupp.mapDomain Fin.castSucc m (Fin.last 4) = 0
  exact Finsupp.mapDomain_of_notMem_range m (Fin.last 4) (by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega)
lemma emb45Exp_zero : emb45Exp 0 = 0 := Finsupp.mapDomain_zero (f := Fin.castSucc)
lemma emb45Exp_add (m n : Fin 4 →₀ ℕ) : emb45Exp (m + n) = emb45Exp m + emb45Exp n :=
  Finsupp.mapDomain_add
lemma emb45Exp_single (i : Fin 4) (k : ℕ) :
    emb45Exp (Finsupp.single i k) = Finsupp.single i.castSucc k :=
  Finsupp.mapDomain_single
def toGeo5 : Poly4 →+* GeoJets5 :=
  (MvPolynomial.rename Fin.castSucc).toRingHom.comp
    (MvPolynomial.map (algebraMap BaseField GeoField))
def proj54 : GeoJets5 →ₐ[GeoField] MvPolynomial (Fin 4) GeoField :=
  MvPolynomial.aeval (Fin.lastCases 0 MvPolynomial.X)
def ext5 (I : Ideal Poly4) : Ideal GeoJets5 :=
  I.map toGeo5 ⊔ Ideal.span {MvPolynomial.X (4 : Fin 5)}
lemma proj54_toGeo5 (f : Poly4) :
    proj54 (toGeo5 f) = MvPolynomial.map (algebraMap BaseField GeoField) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [proj54, toGeo5]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [toGeo5, proj54, Fin.lastCases_castSucc]
lemma proj54_X_last : proj54 (MvPolynomial.X (4 : Fin 5)) = 0 := by
  change proj54 (MvPolynomial.X (Fin.last 4)) = 0
  rw [proj54, MvPolynomial.aeval_X, Fin.lastCases_last]
lemma proj54_rename (g : MvPolynomial (Fin 4) GeoField) :
    proj54 (MvPolynomial.rename Fin.castSucc g) = g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [proj54]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    simp [proj54, Fin.lastCases_castSucc]
private lemma proj54_monomial_emb45 (m4 : Fin 4 →₀ ℕ) (c : GeoField) :
    proj54 (MvPolynomial.monomial (emb45Exp m4) c) = MvPolynomial.monomial m4 c := by
  have hren : MvPolynomial.monomial (emb45Exp m4) c =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial m4 c) := by
    rw [MvPolynomial.rename_monomial]; rfl
  rw [hren, proj54_rename]
private lemma proj54_monomial_of_last_ne_zero {m : Exponent} (hm4 : m 4 ≠ 0) (c : GeoField) :
    proj54 (MvPolynomial.monomial m c) = 0 := by
  have hsplit : m = (m - Finsupp.single (4 : Fin 5) 1) + Finsupp.single (4 : Fin 5) 1 := by
    ext i
    by_cases hi : i = 4
    · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        ite_eq_right (Ne.symm hi), Nat.sub_zero, add_zero]
  have hmul : MvPolynomial.monomial m c =
      MvPolynomial.monomial (m - Finsupp.single (4 : Fin 5) 1) c * MvPolynomial.X 4 := by
    have hX4 : (MvPolynomial.X (4 : Fin 5) : GeoJets5) = MvPolynomial.monomial (Finsupp.single 4 1) 1 := rfl
    rw [hX4, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
  rw [hmul, map_mul, proj54_X_last, mul_zero]
lemma ker_proj54 : RingHom.ker proj54.toRingHom = Ideal.span {MvPolynomial.X (4 : Fin 5)} := by
  apply le_antisymm
  · intro g hg
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hg
    have hsum : g = ∑ m ∈ g.support, MvPolynomial.monomial m (g.coeff m) :=
      g.support_sum_monomial_coeff.symm
    have hzero4 : ∀ m ∈ g.support, m 4 = 0 → False := by
      intro m hm hm4
      let m4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
      have hm_eq : emb45Exp m4 = m := by
        ext i; fin_cases i
        · exact emb45Exp_apply_castSucc m4 0
        · exact emb45Exp_apply_castSucc m4 1
        · exact emb45Exp_apply_castSucc m4 2
        · exact emb45Exp_apply_castSucc m4 3
        · change emb45Exp m4 4 = m 4; rw [emb45Exp_apply_last]; exact hm4.symm
      have hc : (proj54 g).coeff m4 = g.coeff m := by
        conv_lhs => rw [hsum]
        rw [map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m]
        · rw [← hm_eq, proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_left rfl, hm_eq]
        · intro k _ hkm
          by_cases hk4 : k 4 = 0
          · let k4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![k 0, k 1, k 2, k 3]
            have hk_eq : emb45Exp k4 = k := by
              ext i; fin_cases i
              · exact emb45Exp_apply_castSucc k4 0
              · exact emb45Exp_apply_castSucc k4 1
              · exact emb45Exp_apply_castSucc k4 2
              · exact emb45Exp_apply_castSucc k4 3
              · change emb45Exp k4 4 = k 4; rw [emb45Exp_apply_last]; exact hk4.symm
            have hne4 : k4 ≠ m4 := fun heq => hkm (by rw [← hk_eq, ← hm_eq, heq])
            rw [← hk_eq, proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_right hne4]
          · rw [proj54_monomial_of_last_ne_zero hk4]; simp
        · intro hnot; exact (hnot hm).elim
      rw [hg] at hc
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc.symm
    rw [hsum]
    apply Ideal.sum_mem
    intro m hm
    have hm4 : 0 < m 4 := Nat.pos_of_ne_zero (hzero4 m hm)
    have hsplit_m : m = (m - Finsupp.single (4 : Fin 5) 1) + Finsupp.single (4 : Fin 5) 1 := by
      ext i; by_cases hi : i = 4
      · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          ite_eq_right (Ne.symm hi), Nat.sub_zero, add_zero]
    have hmul_m : MvPolynomial.monomial m (g.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single (4 : Fin 5) 1) (g.coeff m) * MvPolynomial.X 4 := by
      have hX4 : (MvPolynomial.X (4 : Fin 5) : GeoJets5) = MvPolynomial.monomial (Finsupp.single 4 1) 1 := rfl
      rw [hX4, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit_m]
    rw [hmul_m]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact proj54_X_last
theorem mem_ext5_iff (I : Ideal Poly4) (g : GeoJets5) :
    g ∈ ext5 I ↔ proj54 g ∈ I.map (MvPolynomial.map (algebraMap BaseField GeoField)) := by
  let ι := algebraMap BaseField GeoField
  constructor
  · intro hg
    refine Submodule.mem_sup.mp hg |>.elim fun a ha => ?_
    rcases ha with ⟨ha, b, hb, rfl⟩
    rw [map_add, show proj54 b = 0 from (RingHom.mem_ker.mp (ker_proj54 ▸ hb)), add_zero]
    have hle : (I.map toGeo5).map proj54.toRingHom ≤ I.map (MvPolynomial.map ι) := by
      rw [Ideal.map_map]
      have hcomp : proj54.toRingHom.comp toGeo5 = MvPolynomial.map ι := by
        apply MvPolynomial.ringHom_ext
        · intro c; exact proj54_toGeo5 (MvPolynomial.C c)
        · intro i; exact proj54_toGeo5 (MvPolynomial.X i)
      rw [hcomp]
    exact hle (Ideal.mem_map_of_mem proj54.toRingHom ha)
  · intro hproj
    have hker : g - MvPolynomial.rename Fin.castSucc (proj54 g) ∈
        Ideal.span {MvPolynomial.X (4 : Fin 5)} := by
      rw [← ker_proj54, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, proj54_rename, sub_self]
    have hren : MvPolynomial.rename Fin.castSucc (proj54 g) ∈ I.map toGeo5 := by
      have hle : (I.map (MvPolynomial.map ι)).map (MvPolynomial.rename Fin.castSucc).toRingHom ≤
          I.map toGeo5 := by
        rw [Ideal.map_map]; rfl
      exact hle (Ideal.mem_map_of_mem _ hproj)
    have hsum : g = MvPolynomial.rename Fin.castSucc (proj54 g) +
        (g - MvPolynomial.rename Fin.castSucc (proj54 g)) := by ring
    rw [hsum]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hren) (Ideal.mem_sup_right hker)
private noncomputable def basisCoord {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) : MvPolynomial (Fin 4) GeoField →ₗ[BaseField] Poly4 where
  toFun p := ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (p.coeff m) α)
  map_add' p q := by
    classical
    ext m
    have hc : ∀ r : MvPolynomial (Fin 4) GeoField,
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
    have hc : ∀ r : MvPolynomial (Fin 4) GeoField,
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
    (α : ιB) (p : MvPolynomial (Fin 4) GeoField) (m : Fin 4 →₀ ℕ) :
    (basisCoord b α p).coeff m = b.repr (p.coeff m) α := by
  classical
  simp only [basisCoord, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]
private lemma basisCoord_mul_map {ιB : Type*} (b : Module.Basis ιB BaseField GeoField)
    (α : ιB) (p : MvPolynomial (Fin 4) GeoField) (a : Poly4) :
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
    (p : MvPolynomial (Fin 4) GeoField) :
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
    (I : Ideal Poly4) (p : MvPolynomial (Fin 4) GeoField) :
    p ∈ I.map (MvPolynomial.map (algebraMap BaseField GeoField)) ↔
      ∀ α, basisCoord b α p ∈ I := by
  let ι := algebraMap BaseField GeoField
  let Jb : Ideal (MvPolynomial (Fin 4) GeoField) :=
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
theorem ext5_colon {J Q : Ideal Poly4} {a : Poly4} (ha : ∀ x : Poly4, x * a ∈ J ↔ x ∈ Q) :
    ∀ x : GeoJets5, x * toGeo5 a ∈ ext5 J ↔ x ∈ ext5 Q := by
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  intro x
  rw [mem_ext5_iff, mem_ext5_iff, map_mul, proj54_toGeo5, mem_map_iff_basisCoord b,
    mem_map_iff_basisCoord b]
  refine forall_congr' fun α => ?_
  rw [basisCoord_mul_map, ha]
theorem ext5_isLeftRegular {P : Ideal Poly4} {D : Poly4}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    IsLeftRegular (Ideal.Quotient.mk (ext5 P) (toGeo5 D)) := by
  have ha : ∀ x : Poly4, x * D ∈ P ↔ x ∈ P := by
    intro x
    constructor
    · intro h
      have h0 : Ideal.Quotient.mk P D * Ideal.Quotient.mk P x = 0 := by
        rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact h
      have hmul : Ideal.Quotient.mk P D * Ideal.Quotient.mk P x =
          Ideal.Quotient.mk P D * 0 := by rw [h0, mul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hreg hmul)
    · intro hx; exact P.mul_mem_right D hx
  intro y1 y2 hy
  obtain ⟨x1, rfl⟩ := Ideal.Quotient.mk_surjective y1
  obtain ⟨x2, rfl⟩ := Ideal.Quotient.mk_surjective y2
  have hsub : (x1 - x2) * toGeo5 D ∈ ext5 P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_comm]
    change Ideal.Quotient.mk (ext5 P) (toGeo5 D) *
        (Ideal.Quotient.mk (ext5 P) x1 - Ideal.Quotient.mk (ext5 P) x2) = 0
    rw [mul_sub, sub_eq_zero]
    exact hy
  have hmem := (ext5_colon ha (x1 - x2)).mp hsub
  exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
theorem ext5_sup_span (P : Ideal Poly4) (D : Poly4) :
    ext5 (P ⊔ Ideal.span {D}) = sectionIdeal (ext5 P) (toGeo5 D) := by
  unfold ext5 sectionIdeal
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  ac_rfl
theorem ext5_bot : ext5 (⊥ : Ideal Poly4) = Ideal.span {MvPolynomial.X (4 : Fin 5)} := by
  simp [ext5]
private lemma finrank_quotient_restrictSupport_baseChange (I : Ideal Poly4)
    (T : Set (Fin 4 →₀ ℕ)) [Finite T] :
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField T).map
        (Ideal.Quotient.mkₐ GeoField (I.map (MvPolynomial.map (algebraMap BaseField GeoField)))).toLinearMap) =
    Module.finrank BaseField
      ((MvPolynomial.restrictSupport BaseField T).map
        (Ideal.Quotient.mkₐ BaseField I).toLinearMap) := by
  classical
  let ι := algebraMap BaseField GeoField
  let b := Module.Basis.ofVectorSpace BaseField GeoField
  let V := MvPolynomial.restrictSupport BaseField T
  let Vg := MvPolynomial.restrictSupport GeoField T
  let W : Submodule BaseField V :=
    Submodule.comap V.subtype (I.restrictScalars BaseField)
  obtain ⟨C, hC⟩ := @Submodule.exists_isCompl BaseField V _ _ _ W
  let qK : V →ₗ[BaseField] (Poly4 ⧸ I) :=
    (Ideal.Quotient.mkₐ BaseField I).toLinearMap.comp V.subtype
  have hkerK : LinearMap.ker qK = W := by
    ext x
    simp [qK, W, Ideal.Quotient.eq_zero_iff_mem]
  have hinjC : Function.Injective (qK.domRestrict C) := by
    intro x y hxy
    have hsub : x.1 - y.1 ∈ LinearMap.ker qK := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hxy
    rw [hkerK] at hsub
    have hbot : x.1 - y.1 ∈ W ⊓ C := ⟨hsub, C.sub_mem x.2 y.2⟩
    rw [hC.inf_eq_bot] at hbot
    exact Subtype.ext (sub_eq_zero.mp hbot)
  have hfinV : Module.Finite BaseField V := by
    let bV := MvPolynomial.basisRestrictSupport BaseField T
    exact Module.Finite.of_basis bV
  have : Module.Finite BaseField C := Module.Finite.of_injective C.subtype Subtype.val_injective
  let eC := Module.Basis.ofVectorSpace BaseField C
  have hdimK : Module.finrank BaseField (V.map (Ideal.Quotient.mkₐ BaseField I).toLinearMap) =
      Module.finrank BaseField C := by
    have hrange : LinearMap.range (qK.domRestrict C) =
        V.map (Ideal.Quotient.mkₐ BaseField I).toLinearMap := by
      ext y
      constructor
      · rintro ⟨⟨c, hc⟩, rfl⟩
        exact ⟨c.1, c.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' : (⟨x, hx⟩ : V) ∈ W ⊔ C := by rw [hC.sup_eq_top]; trivial
        obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.mp hx'
        refine ⟨⟨c, hc⟩, ?_⟩
        change qK c = qK ⟨x, hx⟩
        rw [← hwc, map_add, show qK w = 0 from LinearMap.mem_ker.mp (hkerK ▸ hw), zero_add]
    rw [← hrange]
    exact (LinearEquiv.ofInjective (qK.domRestrict C) hinjC).finrank_eq.symm
  let Ig := I.map (MvPolynomial.map ι)
  let Qtarget := Vg.map (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap
  let img (j : Module.Basis.ofVectorSpaceIndex BaseField C) : Qtarget :=
    ⟨Ideal.Quotient.mk Ig (MvPolynomial.map ι (eC j).1.1),
      ⟨MvPolynomial.map ι (eC j).1.1, by
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]
        intro m hm
        exact ((MvPolynomial.mem_restrictSupport_iff BaseField).mp (eC j).1.2)
          (MvPolynomial.support_map_subset ι _ hm), rfl⟩⟩
  have hli : LinearIndependent GeoField img := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hmem : (∑ i ∈ s, MvPolynomial.C (g i) * MvPolynomial.map ι (eC i).1.1) ∈ Ig := by
      have h0 : Ideal.Quotient.mk Ig (∑ i ∈ s, MvPolynomial.C (g i) * MvPolynomial.map ι (eC i).1.1) = 0 := by
        have hval := congrArg Subtype.val hsum
        rw [Submodule.coe_sum] at hval
        simp only [SetLike.val_smul, img, Algebra.smul_def, ZeroMemClass.coe_zero] at hval
        rw [map_sum]
        convert hval using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]; rfl
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [mem_map_iff_basisCoord b] at hmem
    have hcoord : ∀ α, (∑ i ∈ s, b.repr (g i) α • (eC i).1.1) ∈ I := by
      intro α
      have hα := hmem α
      rw [map_sum] at hα
      have heq : (∑ i ∈ s, basisCoord b α (MvPolynomial.C (g i) * MvPolynomial.map ι (eC i).1.1)) =
          ∑ i ∈ s, b.repr (g i) α • (eC i).1.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [basisCoord_mul_map]
        have hC : basisCoord b α (MvPolynomial.C (g i)) = MvPolynomial.C (b.repr (g i) α) := by
          ext m; rw [basisCoord_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs <;> simp
        rw [hC, MvPolynomial.smul_eq_C_mul]
      rwa [heq] at hα
    have hzero_α : ∀ α, b.repr (g j) α = 0 := by
      intro α
      have hW : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1,
          V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ W := hcoord α
      have hCmem : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1,
          V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ C := by
        have : (∑ i ∈ s, b.repr (g i) α • (eC i).1 : V) ∈ C :=
          C.sum_mem fun i _ => C.smul_mem _ (eC i).2
        convert this using 1
        apply Subtype.ext; simp
      have hbot : (⟨∑ i ∈ s, b.repr (g i) α • (eC i).1.1,
          V.sum_mem fun i _ => V.smul_mem _ (eC i).1.2⟩ : V) ∈ W ⊓ C := ⟨hW, hCmem⟩
      rw [hC.inf_eq_bot] at hbot
      have hsumC : ∑ i ∈ s, b.repr (g i) α • eC i = 0 := by
        apply Subtype.ext; apply Subtype.ext
        simpa using congrArg Subtype.val hbot
      exact (linearIndependent_iff'.mp eC.linearIndependent s (fun i => b.repr (g i) α) hsumC) j hj
    have hrep := b.linearCombination_repr (g j)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    rw [← hrep]
    exact Finset.sum_eq_zero fun α _ => by rw [hzero_α α, zero_smul]
  have hsp : ⊤ ≤ Submodule.span GeoField (Set.range img) := by
    rintro ⟨y, ⟨p, hp, rfl⟩⟩ _
    obtain ⟨S, hS⟩ := basisCoord_reconstruct b p
    have hcoord_mem : ∀ α ∈ S, basisCoord b α p ∈ V := by
      intro α _
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro m hm
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, basisCoord_coeff] at hm
      have hpm : p.coeff m ≠ 0 := fun h0 => hm (by rw [h0, map_zero, Finsupp.zero_apply])
      exact ((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp))
        (MvPolynomial.mem_support_iff.mpr hpm)
    have hdecomp : ∀ α (hα : α ∈ S),
        ∃ (w : Poly4) (f : Module.Basis.ofVectorSpaceIndex BaseField C →₀ BaseField),
          w ∈ I ∧ basisCoord b α p = w + ∑ i ∈ f.support, f i • (eC i).1.1 := by
      intro α hα
      have hv : (⟨basisCoord b α p, hcoord_mem α hα⟩ : V) ∈ W ⊔ C := by
        rw [hC.sup_eq_top]; trivial
      obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.mp hv
      refine ⟨w.1, eC.repr ⟨c, hc⟩, hw, ?_⟩
      have hc_eq : c = (∑ i ∈ (eC.repr ⟨c, hc⟩).support, (eC.repr ⟨c, hc⟩ i) • eC i).1 := by
        have hrep := eC.linearCombination_repr ⟨c, hc⟩
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
        exact congrArg Subtype.val hrep.symm
      have hval : basisCoord b α p = w.1 + c.1 := (congrArg Subtype.val hwc).symm
      rw [hval]
      conv_lhs => rw [hc_eq]
      simp only [Submodule.coe_sum, SetLike.val_smul]
    choose w_of f_of hw_of hdecomp_eq using hdecomp
    have hmk_eq : (⟨(Ideal.Quotient.mkₐ GeoField Ig).toLinearMap p, ⟨p, hp, rfl⟩⟩ : Qtarget) =
        ∑ α ∈ S.attach, ∑ i ∈ (f_of α.1 α.2).support,
          (b α.1 * ι (f_of α.1 α.2 i)) • img i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_sum, SetLike.val_smul]
      change Ideal.Quotient.mk Ig p =
        ∑ α ∈ S.attach, ∑ i ∈ (f_of α.1 α.2).support,
          (b α.1 * ι (f_of α.1 α.2 i)) • Ideal.Quotient.mk Ig (MvPolynomial.map ι (eC i).1.1)
      conv_lhs => rw [hS]
      rw [map_sum, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hdecomp_eq α.1 α.2, map_add, mul_add, map_add,
        show Ideal.Quotient.mk Ig (MvPolynomial.C (b α.1) * MvPolynomial.map ι (w_of α.1 α.2)) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hw_of α.1 α.2))),
        zero_add, map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, map_mul, MvPolynomial.map_C, map_mul,
        ← mul_assoc, ← map_mul (Ideal.Quotient.mk Ig), ← map_mul MvPolynomial.C]
      exact (Algebra.smul_def (R := GeoField) (A := MvPolynomial (Fin 4) GeoField ⧸ Ig)
        (b α.1 * ι (f_of α.1 α.2 i)) _).symm
    rw [hmk_eq]
    refine Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bTarget := Module.Basis.mk hli hsp
  rw [hdimK, Module.finrank_eq_card_basis bTarget, Module.finrank_eq_card_basis eC]
private lemma quotient_image_finrank_gen {F R S : Type*} [Field F] [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] (V : Submodule F R) (I : Ideal R) (J : Ideal S)
    (φ : R →ₐ[F] S) (hle : I ≤ J.comap φ) (hmem : ∀ x ∈ V, φ x ∈ J → x ∈ I) :
    Module.finrank F (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) =
    Module.finrank F ((V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap) := by
  let ψ : (R ⧸ I) →ₐ[F] (S ⧸ J) := Ideal.quotientMapₐ J φ hle
  have hmap : (V.map (Ideal.Quotient.mkₐ F I).toLinearMap).map ψ.toLinearMap =
      (V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap := by
    ext y; simp [Submodule.mem_map, ψ]
  rw [← hmap]
  have hinj : Function.Injective (ψ.toLinearMap.domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap)) := by
    rintro ⟨_, ⟨x1, hx1, rfl⟩⟩ ⟨_, ⟨x2, hx2, rfl⟩⟩ heq
    apply Subtype.ext
    change Ideal.Quotient.mk I x1 = Ideal.Quotient.mk I x2
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    apply hmem (x1 - x2) (V.sub_mem hx1 hx2)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
    exact heq
  rw [← LinearMap.range_domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) ψ.toLinearMap]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq
theorem affineHilbertFunction_ext5_eq (I : Ideal Poly4) (S : Set (Fin 4 →₀ ℕ)) [Finite S]
    (h0 : (0 : Fin 4 →₀ ℕ) ∈ S) (N : ℕ) :
    MvPolynomial.affineHilbertFunction
      ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S))) N =
    MvPolynomial.affineHilbertFunction
      (I.comap (MvPolynomial.monomialMap BaseField S)) N := by
  classical
  let ι := algebraMap BaseField GeoField
  have hS5_0 : (0 : Exponent) ∈ emb45Exp '' S := ⟨0, h0, emb45Exp_zero⟩
  have himg_nsmul : N • (emb45Exp '' S) = emb45Exp '' (N • S) := by
    induction N with
    | zero =>
      ext m
      simp only [zero_smul, Set.mem_zero, Set.mem_image]
      constructor
      · rintro rfl; exact ⟨0, rfl, emb45Exp_zero⟩
      · rintro ⟨a, rfl, rfl⟩; exact emb45Exp_zero
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, ih]
      ext m
      constructor
      · rintro ⟨a, ⟨a4, ha4, rfl⟩, b, ⟨b4, hb4, rfl⟩, rfl⟩
        exact ⟨a4 + b4, Set.add_mem_add ha4 hb4, emb45Exp_add a4 b4⟩
      · rintro ⟨c4, ⟨a4, ha4, b4, hb4, rfl⟩, rfl⟩
        exact ⟨emb45Exp a4, ⟨a4, ha4, rfl⟩, emb45Exp b4, ⟨b4, hb4, rfl⟩, (emb45Exp_add a4 b4).symm⟩

  have hRHS := quotient_image_finrank_gen
    (MvPolynomial.restrictTotalDegree S BaseField N)
    (I.comap (MvPolynomial.monomialMap BaseField S)) I
    (MvPolynomial.monomialMap BaseField S) le_rfl (fun _ _ h => h)
  have hLHS := quotient_image_finrank_gen
    (MvPolynomial.restrictTotalDegree (emb45Exp '' S) GeoField N)
    ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S))) (ext5 I)
    (MvPolynomial.monomialMap GeoField (emb45Exp '' S)) le_rfl (fun _ _ h => h)
  have haffK : (MvPolynomial.restrictTotalDegree S BaseField N).map
      (MvPolynomial.monomialMap BaseField S).toLinearMap =
      MvPolynomial.restrictSupport BaseField (N • S) := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0
        (MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mp hp)
    · rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩

      have hex : ∀ (k : ℕ) {m : Fin 4 →₀ ℕ}, m ∈ k • S →
          ∃ p : MvPolynomial S BaseField, p.totalDegree ≤ k ∧
            MvPolynomial.monomialMap BaseField S p = MvPolynomial.monomial m 1 := by
        intro k
        induction k with
        | zero =>
          intro m hm; simp only [zero_smul, Set.mem_zero] at hm; subst hm
          exact ⟨1, by simp, by simp⟩
        | succ k ih =>
          intro m hm
          rw [succ_nsmul] at hm
          rcases hm with ⟨a, ha, b, hb, rfl⟩
          obtain ⟨p, hp, hmp⟩ := ih ha
          refine ⟨p * MvPolynomial.X ⟨b, hb⟩, ?_, ?_⟩
          · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]; omega)
          · rw [map_mul, hmp, MvPolynomial.monomialMap_X, MvPolynomial.monomial_mul_monomial, mul_one]
      obtain ⟨p, hp, hmp⟩ := hex N hm
      exact ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp, hmp⟩
  have haffG : (MvPolynomial.restrictTotalDegree (emb45Exp '' S) GeoField N).map
      (MvPolynomial.monomialMap GeoField (emb45Exp '' S)).toLinearMap =
      MvPolynomial.restrictSupport GeoField (N • (emb45Exp '' S)) :=
    K1_13_6_2_4_1_2.affine_image (emb45Exp '' S) hS5_0 N
  change Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree (emb45Exp '' S) GeoField N).map
        (Ideal.Quotient.mkₐ GeoField ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S)))).toLinearMap) =
    Module.finrank BaseField
      ((MvPolynomial.restrictTotalDegree S BaseField N).map
        (Ideal.Quotient.mkₐ BaseField (I.comap (MvPolynomial.monomialMap BaseField S))).toLinearMap)
  rw [hLHS, hRHS, haffG, haffK, himg_nsmul]

  let Ig := I.map (MvPolynomial.map ι)
  let eqv : (GeoJets5 ⧸ ext5 I) ≃ₗ[GeoField] (MvPolynomial (Fin 4) GeoField ⧸ Ig) :=
    LinearEquiv.ofBijective
      (Ideal.Quotient.liftₐ (ext5 I) ((Ideal.Quotient.mkₐ GeoField Ig).comp proj54) (fun g hg => by
        change Ideal.Quotient.mk Ig (proj54 g) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_ext5_iff I g).mp hg))).toLinearMap
      ⟨by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hsub : proj54 (a - b) ∈ Ig := by
          rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          exact hxy
        exact sub_eq_zero.mp (by
          rw [← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_ext5_iff I (a - b)).mpr hsub)),
       by
        intro y
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨Ideal.Quotient.mk (ext5 I) (MvPolynomial.rename Fin.castSucc q), ?_⟩
        change Ideal.Quotient.mk Ig (proj54 (MvPolynomial.rename Fin.castSucc q)) = Ideal.Quotient.mk Ig q
        rw [proj54_rename]⟩
  have hmap_eq : ((MvPolynomial.restrictSupport GeoField (emb45Exp '' (N • S))).map
      (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap).map eqv.toLinearMap =
      (MvPolynomial.restrictSupport GeoField (N • S)).map
        (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨proj54 p, ?_, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff] at hp ⊢
      intro m4 hm4
      have hc : (proj54 p).coeff m4 = p.coeff (emb45Exp m4) := by
        have hsum := p.support_sum_monomial_coeff
        conv_lhs => rw [← hsum, map_sum, MvPolynomial.coeff_sum]
        by_cases hmem : emb45Exp m4 ∈ p.support
        · rw [Finset.sum_eq_single (emb45Exp m4)]
          · rw [proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_left rfl]
          · intro k hk hkne
            obtain ⟨k4, _, rfl⟩ := hp hk
            have hne4 : k4 ≠ m4 := fun h => hkne (congrArg emb45Exp h)
            rw [proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_right hne4]
          · intro hnot; exact (hnot hmem).elim
        · have h0 : p.coeff (emb45Exp m4) = 0 := MvPolynomial.notMem_support_iff.mp hmem
          rw [h0]
          apply Finset.sum_eq_zero
          intro k hk
          obtain ⟨k4, _, rfl⟩ := hp hk
          have hne4 : k4 ≠ m4 := fun h => hmem (h ▸ hk)
          rw [proj54_monomial_emb45, MvPolynomial.coeff_monomial, ite_eq_right hne4]
      have hne : p.coeff (emb45Exp m4) ≠ 0 := by
        rw [← hc]; exact MvPolynomial.mem_support_iff.mp hm4
      obtain ⟨k4, hk4, hEq⟩ := hp (MvPolynomial.mem_support_iff.mpr hne)
      exact (emb45Exp.injective hEq) ▸ hk4
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Ideal.Quotient.mk (ext5 I) (MvPolynomial.rename Fin.castSucc q),
        ⟨MvPolynomial.rename Fin.castSucc q, ?_, rfl⟩, ?_⟩
      · rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff] at hq ⊢
        intro m hm
        rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
        obtain ⟨m4, hm4, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨m4, hq hm4, rfl⟩
      · change Ideal.Quotient.mk Ig (proj54 (MvPolynomial.rename Fin.castSucc q)) = Ideal.Quotient.mk Ig q
        rw [proj54_rename]
  have hfin_eq : Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField (emb45Exp '' (N • S))).map
        (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) =
      Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (N • S)).map
          (Ideal.Quotient.mkₐ GeoField Ig).toLinearMap) := by
    rw [← hmap_eq]
    exact (Submodule.equivMapOfInjective eqv.toLinearMap eqv.injective _).finrank_eq
  rw [hfin_eq]
  have hfinNS : (N • S).Finite := by
    have hstep : ∀ k : ℕ, (k • S).Finite := fun k => by
      induction k with
      | zero => simp
      | succ n ih => rw [succ_nsmul]; exact ih.add (Set.toFinite S)
    exact hstep N
  have : Finite ↑(N • S) := hfinNS.to_subtype
  exact finrank_quotient_restrictSupport_baseChange I (N • S)
theorem affineHilbertPolynomial_ext5_eq (I : Ideal Poly4) (S : Set (Fin 4 →₀ ℕ)) [Finite S]
    (h0 : (0 : Fin 4 →₀ ℕ) ∈ S) :
    MvPolynomial.affineHilbertPolynomial
      ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S))) =
    MvPolynomial.affineHilbertPolynomial
      (I.comap (MvPolynomial.monomialMap BaseField S)) := by
  obtain ⟨N0, hN0⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial
    (I.comap (MvPolynomial.monomialMap BaseField S))
  symm
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
  rw [hN0 N hN, affineHilbertFunction_ext5_eq I S h0 N]
def lastSlotSet : Set Exponent := {0, Finsupp.single (4 : Fin 5) 1}
lemma lastSlotSet_finite : lastSlotSet.Finite :=
  (Set.finite_singleton _).union (Set.finite_singleton _)
instance instFiniteLastSlotSet : Finite lastSlotSet := lastSlotSet_finite.to_subtype
lemma lastSlotSet_nsmul_finite (k : ℕ) : (k • lastSlotSet).Finite := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul]; exact ih.add lastSlotSet_finite
lemma zero_mem_nsmul_lastSlotSet (k : ℕ) : (0 : Exponent) ∈ k • lastSlotSet := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    have h0 : (0 : Exponent) ∈ lastSlotSet := Or.inl rfl
    simpa only [add_zero] using Set.add_mem_add ih h0
def LengthAt4 (J P : Ideal Poly4) (hP : P.IsPrime) : ℕ∞ :=
  letI := hP
  let A := Localization.AtPrime P
  Module.length A (A ⧸ J.map (algebraMap Poly4 A))
def DimLE4 (P : Ideal Poly4) (d : ℕ) : Prop := DimLE (ext5 P) d
theorem dimLE4_bot : DimLE4 (⊥ : Ideal Poly4) 4 := by
  unfold DimLE4
  rw [ext5_bot]
  have h5 : DimLE (⊥ : Ideal GeoJets5) 5 := K1_13_6_2_4.ambient_dim
  have hreg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5) (MvPolynomial.X (4 : Fin 5))) := by
    intro a b hab
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hq : Ideal.Quotient.mk (⊥ : Ideal GeoJets5) (MvPolynomial.X (4 : Fin 5) * (p - q)) = 0 := by
      rw [map_mul, map_sub, mul_sub, sub_eq_zero]; exact hab
    have h0 : MvPolynomial.X (4 : Fin 5) * (p - q) = 0 :=
      Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    have hpq : p - q = 0 := (mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero _)
    exact congrArg (Ideal.Quotient.mk ⊥) (sub_eq_zero.mp hpq)
  have hd := dim_le_after_section (P := (⊥ : Ideal GeoJets5)) (D := MvPolynomial.X (4 : Fin 5))
    (d := 4) hreg h5
  simpa [sectionIdeal] using hd
theorem dimLE4_of_le {P Q : Ideal Poly4} {d : ℕ} (h : P ≤ Q) (hP : DimLE4 P d) : DimLE4 Q d :=
  K1_13_6_2_4_2.dim_mono (sup_le_sup_right (Ideal.map_mono h) _) hP
theorem dimLE4_after_section {P : Ideal Poly4} {D : Poly4} {d : ℕ}
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) (hd : DimLE4 P (d + 1)) :
    DimLE4 (P ⊔ Ideal.span {D}) d := by
  unfold DimLE4
  rw [ext5_sup_span]
  exact dim_le_after_section (ext5_isLeftRegular hreg) hd
theorem one_le_lengthAt4 {J P : Ideal Poly4} (h : J.IsMinimalPrime P) :
    (1 : ℕ∞) ≤ LengthAt4 J P h.isPrime := by
  have := h.isPrime
  let A := Localization.AtPrime P
  have hne : J.map (algebraMap Poly4 A) ≠ ⊤ := by
    have hle := Ideal.map_mono (f := algebraMap Poly4 A) h.le
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P A] at hle
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle
  have : Nontrivial (A ⧸ J.map (algebraMap Poly4 A)) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'
def pointKer4 (x : Fin 4 → BaseField) : Ideal Poly4 :=
  RingHom.ker (MvPolynomial.eval x)
theorem pointKer4_injective : Function.Injective pointKer4 := by
  intro x y h
  funext i
  have hx : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointKer4 x := by
    simp [pointKer4, RingHom.mem_ker]
  have hy := RingHom.mem_ker.mp (h ▸ hx : _ ∈ pointKer4 y)
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hy
  exact hy.symm
theorem point_component_poly4 {C : Ideal Poly4} (hprime : C.IsPrime) (hdim : DimLE4 C 1)
    {z : Fin 4 → BaseField} (hz : C ≤ pointKer4 z) {D : Poly4} (hprop : D ∉ C)
    (hD : MvPolynomial.eval z D = 0) :
    ∃ hm : (C ⊔ Ideal.span {D}).IsMinimalPrime (pointKer4 z),
      (1 : ℕ∞) ≤ LengthAt4 (C ⊔ Ideal.span {D}) (pointKer4 z) hm.isPrime := by
  have hmax : (pointKer4 z).IsMaximal := by
    have hsurj : Function.Surjective (MvPolynomial.eval z) := fun c => ⟨MvPolynomial.C c, by simp⟩
    let eqv := RingHom.quotientKerEquivOfSurjective hsurj
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
      (eqv.toMulEquiv.isField (Field.toIsField BaseField))
  have := hprime
  have hreg : IsLeftRegular (Ideal.Quotient.mk C D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  have hdim0 : DimLE4 (C ⊔ Ideal.span {D}) 0 := dimLE4_after_section hreg hdim
  have hmin : (C ⊔ Ideal.span {D}).IsMinimalPrime (pointKer4 z) := by
    refine ⟨⟨hmax.isPrime, sup_le hz ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hD))⟩, ?_⟩
    intro P hP hPle
    have := hP.1
    have hP0 : DimLE4 P 0 := dimLE4_of_le hP.2 hdim0
    let S1 : Set (Fin 4 →₀ ℕ) := Support3Cap 1 1 1 1
    have h0S1 : (0 : Fin 4 →₀ ℕ) ∈ S1 := by simp [S1, Support3Cap]
    have hP_hilb : (MvPolynomial.affineHilbertPolynomial
        (P.comap (MvPolynomial.monomialMap BaseField S1))).natDegree = 0 := by
      rw [← affineHilbertPolynomial_ext5_eq P S1 h0S1]
      let φ := Ideal.quotientMapₐ (ext5 P) (MvPolynomial.monomialMap GeoField (emb45Exp '' S1)) le_rfl
      have hdeg := (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective φ
        Ideal.quotientMap_injective).trans (K1_13_6_2_4_2.hilbert_degree_le hP0)
      omega
    have hfinS1 : Module.Finite BaseField
        (MvPolynomial S1 BaseField ⧸ P.comap (MvPolynomial.monomialMap BaseField S1)) :=
      MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hP_hilb
    have hsurjS1 : Function.Surjective (MvPolynomial.monomialMap BaseField S1) := by
      apply MvPolynomial.monomialMap_surjective
      intro i
      fin_cases i <;> simp [S1, Support3Cap]
    let ψ := (Ideal.Quotient.mkₐ BaseField P).comp (MvPolynomial.monomialMap BaseField S1)
    have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hsurjS1
    have hkerψ : RingHom.ker ψ = P.comap (MvPolynomial.monomialMap BaseField S1) := by
      ext f; simp [ψ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    let eqvP := (Ideal.quotientEquivAlgOfEq BaseField hkerψ.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hψ)
    have hfinP : Module.Finite BaseField (Poly4 ⧸ P) :=
      Module.Finite.equiv eqvP.toLinearEquiv
    have hdomP : IsDomain (Poly4 ⧸ P) := Ideal.Quotient.isDomain P
    have : Algebra.IsIntegral BaseField (Poly4 ⧸ P) := Algebra.IsIntegral.of_finite BaseField (Poly4 ⧸ P)
    have hfieldP : IsField (Poly4 ⧸ P) :=
      (Algebra.IsIntegral.isField_iff_isField (R := BaseField) (S := Poly4 ⧸ P)
        (RingHom.injective (algebraMap BaseField (Poly4 ⧸ P)))).mp
        (Field.toIsField BaseField)
    have hPmax : P.IsMaximal := Ideal.Quotient.maximal_ideal_iff_isField_quotient P |>.mpr hfieldP
    exact (hPmax.eq_of_le hmax.ne_top hPle).ge
  exact ⟨hmin, one_le_lengthAt4 hmin⟩
end
end Koala7000.Bezout3Cap
end
