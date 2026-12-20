import ProximityPrize.SubmissionLower.FiveCylinder7044
import ProximityPrize.SubmissionLower.FiveBox7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 185000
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

abbrev space (A : Set Exponent) := MvPolynomial.restrictSupport GeoField A
abbrev spanQ (A : Set Exponent) (J : Ideal GeoJets5) :=
  (space A).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap
abbrev rankQ (A : Set Exponent) (J : Ideal GeoJets5) := Module.finrank GeoField (spanQ A J)

def expand (A : Set Exponent) (k : ℕ) : (Fin (k+1) → space A) →ₗ[GeoField] GeoJets5 where
  toFun u := ∑ j, (u j : GeoJets5) * (MvPolynomial.X 4 ^ (j : ℕ))
  map_add' f g := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

lemma expand_at {A : Set Exponent} {k : ℕ} (i : Fin (k+1)) (f : space A) :
    expand A k (fun j => if j = i then f else 0) =
      (f : GeoJets5) * MvPolynomial.X 4 ^ (i : ℕ) := by
  classical
  change (∑ j : Fin (k+1), (((if j = i then f else 0) : space A) : GeoJets5) *
    MvPolynomial.X 4 ^ (j : ℕ)) = _
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj,Submodule.coe_zero,zero_mul]
  · simp

lemma expand_monomial {A : Set Exponent} {k : ℕ} {a : Exponent} (ha : a ∈ A)
    {j : ℕ} (hj : j ≤ k) :
    MvPolynomial.monomial (a + Finsupp.single (4 : Fin 5) j) (1 : GeoField) ∈
      LinearMap.range (expand A k) := by
  let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  let f : space A := ⟨MvPolynomial.monomial a 1,
    by rw [space,MvPolynomial.monomial_mem_restrictSupport]; exact Or.inl ha⟩
  refine ⟨_,(expand_at i f).trans ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial]
  change MvPolynomial.monomial a (1 : GeoField) *
    MvPolynomial.monomial (Finsupp.single (4 : Fin 5) j) 1 = _
  rw [MvPolynomial.monomial_mul_monomial,one_mul]

lemma expand_range (A : Set Exponent) (k : ℕ) :
    LinearMap.range (expand A k) = space (A + k • lastSlotSet) := by
  classical
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    change (∑ j, (u j : GeoJets5) * (MvPolynomial.X 4 ^ (j : ℕ))) ∈
      MvPolynomial.restrictSupport GeoField (A + k • lastSlotSet)
    rw [MvPolynomial.restrictSupport_add]
    refine Submodule.sum_mem _ fun j _ => Submodule.mul_mem_mul (u j).property ?_
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mem_restrictSupport]
    exact Or.inl ((last_interval _ _).mpr ⟨_,Nat.le_of_lt_succ j.isLt,rfl⟩)
  change MvPolynomial.restrictSupport GeoField (A + k • lastSlotSet) ≤ _
  rw [MvPolynomial.restrictSupport_eq_span,Submodule.span_le,Set.image_subset_iff]
  rintro _ ⟨a,ha,b,hb,rfl⟩
  obtain ⟨j,hj,rfl⟩ := (last_interval k b).mp hb
  exact expand_monomial ha hj

lemma ground_lift {A : Set Exponent} (ha : ∀ m ∈ A, m 4 = 0) (f : space A) :
    MvPolynomial.rename Fin.castSucc (proj54 (f : GeoJets5)) = f := by
  let g : GeoJets5 := f
  change MvPolynomial.rename Fin.castSucc (proj54 g) = g
  conv_lhs => rw [g.as_sum,map_sum,map_sum]
  conv_rhs => rw [g.as_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm4 := ha m (f.property hm)
  let a := Finsupp.equivFunOnFinite.symm ![m 0,m 1,m 2,m 3]
  have he : emb45Exp a = m := by
    ext i; fin_cases i
    · exact emb45Exp_apply_castSucc a 0
    · exact emb45Exp_apply_castSucc a 1
    · exact emb45Exp_apply_castSucc a 2
    · exact emb45Exp_apply_castSucc a 3
    · exact (emb45Exp_apply_last a).trans hm4.symm
  have hx : MvPolynomial.monomial m (g.coeff m) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial a (g.coeff m)) := by
    rw [MvPolynomial.rename_monomial]; exact congrArg (fun b => MvPolynomial.monomial b (g.coeff m)) he.symm
  rw [hx,proj54_rename]

lemma expand_mem {A : Set Exponent} (ha : ∀ m ∈ A, m 4 = 0) (S : Ideal Poly4)
    (k : ℕ) (u : Fin (k+1) → space A) :
    expand A k u ∈ geo (S.map Polynomial.C) ↔ ∀ i, (u i : GeoJets5) ∈ ext5 S := by
  let p : Polynomial Geo4 := ∑ i, Polynomial.C (proj54 (u i)) * Polynomial.X ^ (i : ℕ)
  have he : pack GeoField p = expand A k u := by
    unfold p
    rw [map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul,pack_C,ground_lift ha,map_pow,pack_X]
  rw [← he,← ground_pack,mem_pack,Ideal.mem_map_C_iff]
  have hcoeff (n : ℕ) : p.coeff n = if hn : n < k+1 then proj54 (u ⟨n,hn⟩) else 0 := by
    unfold p
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hn
    · rw [Finset.sum_eq_single (⟨n,hn⟩ : Fin (k+1)),ite_eq_left rfl]
      · exact fun i _ hi => ite_eq_right (fun h => hi (Fin.ext h.symm))
      · simp
    · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  simp only [hcoeff,Koala7000.Bezout3Cap.mem_ext5_iff]
  constructor
  · intro h i
    have hh := h i
    rw [dite_eq_left i.isLt] at hh
    exact hh
  · intro h n; split
    · exact h _
    · exact Ideal.zero_mem _


end
end Koala7044.Five
