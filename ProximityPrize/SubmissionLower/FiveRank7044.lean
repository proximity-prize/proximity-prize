import ProximityPrize.SubmissionLower.FiveSlices7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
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

lemma expand_base (A : Set Exponent) (S : Ideal Poly4) (k : ℕ) :
    spanQ (A + k • lastSlotSet) (ext5 S) = spanQ A (ext5 S) := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    rw [← expand_range] at hp
    obtain ⟨u,rfl⟩ := hp
    refine ⟨u 0,(u 0).property,?_⟩
    change Ideal.Quotient.mk (ext5 S) (u 0) = Ideal.Quotient.mk (ext5 S)
      (∑ j, (u j : GeoJets5) * MvPolynomial.X 4 ^ (j : ℕ))
    have hz : Ideal.Quotient.mk (ext5 S) (MvPolynomial.X 4) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rw [map_sum,Finset.sum_eq_single (0 : Fin (k+1))]
    · simp
    · intro i _ hi
      rw [map_mul,map_pow,hz,zero_pow (show i.val ≠ 0 from fun h => hi (Fin.ext h)),mul_zero]
    · simp
  · apply Submodule.map_mono
    apply MvPolynomial.restrictSupport_mono
    intro a ha
    exact ⟨a,ha,0,zero_mem_nsmul_lastSlotSet _,add_zero _⟩

lemma expand_rank {A : Set Exponent} [Finite A] (ha : ∀ m ∈ A, m 4 = 0) (S : Ideal Poly4)
    (k : ℕ) : rankQ (A + k • lastSlotSet) (geo (S.map Polynomial.C)) =
      (k + 1) * rankQ A (ext5 S) := by
  let V := space A
  let J := geo (S.map Polynomial.C)
  let φ := (Ideal.Quotient.mkₐ GeoField J).toLinearMap.comp (expand A k)
  let ψ := (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap.comp V.subtype
  let ρ := ψ.rangeRestrict.compLeft (Fin (k+1))
  have hs : Function.Surjective ρ := by
    intro u
    have hi : ∀ i, ∃ p, ψ.rangeRestrict p = u i := fun i =>
      LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict ψ) _
    choose p hp using hi
    exact ⟨p,funext hp⟩
  have hk : LinearMap.ker φ = LinearMap.ker ρ := by
    ext u
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change Ideal.Quotient.mk J (expand A k u) = 0 ↔ ρ u = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,expand_mem ha,funext_iff]
    apply forall_congr'
    intro i
    rw [Subtype.ext_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have he := φ.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (ρ.quotKerEquivOfSurjective hs))
  have h1 : LinearMap.range φ = spanQ (A + k • lastSlotSet) J := by
    unfold φ
    rw [LinearMap.range_comp,expand_range]
  have h2 : LinearMap.range ψ = spanQ A (ext5 S) := by
    unfold ψ
    rw [LinearMap.range_comp,Submodule.range_subtype]
  let := Fintype.ofFinite A
  have hV : Module.Finite GeoField V := Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField A)
  have hf : Module.Finite GeoField (LinearMap.range ψ) := Module.Finite.range _
  have h := he.finrank_eq
  rw [Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  have he1 := congrArg (fun U : Submodule GeoField (GeoJets5 ⧸ J) => Module.finrank GeoField U) h1
  have he2 := congrArg (fun U : Submodule GeoField (GeoJets5 ⧸ ext5 S) => Module.finrank GeoField U) h2
  exact he1.symm.trans (h.trans (congrArg (fun z : ℕ => (k+1)*z) he2))


end
end Koala7044.Five
