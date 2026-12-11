import ProximityPrize.SubmissionLower.AnchorNinth82190
import ProximityPrize.SubmissionLower.Final50Price
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.Low48PrimaryPivotRect
import ProximityPrize.SubmissionLower.R6960Low6960Retained
import ProximityPrize.SubmissionLower.RingHomShortcuts

set_option Elab.async true
-- merged module: R6960Low6960SurfaceLinearFour
section
set_option Elab.async true

-- merged module R6960Low6960Inventory
section Merged_R6960Low6960Inventory

-- merged module Euler50Price
section Merged_Euler50Price

set_option Elab.async true
namespace Euler50Price
noncomputable section
open P3 (I K node)
open K1_13 (Geom extend Row Shape shape Fits InBox Contact chart liftedChart mixed32 ceilDiv atJet
  OnFactor FatEligible OrderAt indexDegree)
open scoped BigOperators Polynomial





def ActiveFits (f : Row 4) (K : ℕ) : Prop :=
  ∀ m ∈ f.support, m 0 + 2*m 1 + 2*m 2 + 2*m 3 ≤ K





















































end
end Euler50Price

end Merged_Euler50Price

-- merged module Euler50GeoCover
section Merged_Euler50GeoCover
set_option Elab.async true
namespace Euler50GeoLead
open K1_13 (Geom Row shape indexDegree)
open K1_13_1 (topView topView_degree anchorLead anchorLead_ne indexDegree_eq)
open MvPolynomial
open scoped Polynomial
theorem term_weight (P : Row 4) (m : Fin 3 →₀ ℕ) (hm : m ∈ (anchorLead P).support) :
    ∃ u ∈ P.support, ∀ w : Fin 4 → ℕ,
      m.weight (fun i => w i.castSucc) + (shape P).t * w 3 = u.weight w := by
  classical
  let k := (topView P).natDegree
  let c := rename finSuccEquivLast P
  have hc : c.coeff (m.optionElim k) = (anchorLead P).coeff m :=
    (optionEquivLeft_coeff_coeff _ _ _ _).symm
  have hs : m.optionElim k ∈ c.support :=
    mem_support_iff.mpr (by rw [hc]; exact mem_support_iff.mp hm)
  rw [show c = rename finSuccEquivLast P from rfl,
    support_rename_of_injective finSuccEquivLast.injective] at hs
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hs
  refine ⟨u, hu, fun w => ?_⟩
  let w' : Option (Fin 3) → ℕ := fun v => v.elim (w 3) (fun i => w i.castSucc)
  have hlast : finSuccEquivLast (3 : Fin 4) = none := finSuccEquivLast_last
  have hw : ∀ i : Fin 4, w' (finSuccEquivLast i) = w i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [w', hlast, show Fin.last 3 = (3 : Fin 4) by rfl]
    · simp [w']
  have hweight : (m.optionElim k).weight w' = u.weight w := by
    rw [← he]
    simp only [Finsupp.weight_apply, smul_eq_mul]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; rw [Nat.add_mul])]
    simp only [hw]
  rw [Finsupp.weight_optionElim] at hweight
  simpa only [w', Option.elim, k, topView_degree, smul_eq_mul, Nat.add_comm, Nat.mul_comm] using hweight
theorem lead_degree (P : Row 4) (hP : P ≠ 0) :
    (anchorLead P).totalDegree + (shape P).t ≤ P.totalDegree := by
  classical
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ ((support_nonempty.mpr (anchorLead_ne hP))) (fun m => m.weight (1 : Fin 3 → ℕ))
  obtain ⟨u, hu, hw⟩ := term_weight P m hm
  have h := (hw (1 : Fin 4 → ℕ)).le.trans (le_weightedTotalDegree _ hu)
  rw [← weightedTotalDegree_one, weightedTotalDegree, he, ← weightedTotalDegree_one]
  have hconst : (fun i : Fin 3 => (1 : Fin 4 → ℕ) i.castSucc) = (1 : Fin 3 → ℕ) := rfl
  rw [hconst] at h
  simpa only [Pi.one_apply, Nat.mul_one] using h
theorem lead_index (P : Row 4) (hP : P ≠ 0) :
    indexDegree (anchorLead P) + 3 * (shape P).t ≤ indexDegree P := by
  classical
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr (anchorLead_ne hP)) (fun m => m.weight (fun i : Fin 3 => i.val))
  obtain ⟨u, hu, hw⟩ := term_weight P m hm
  rw [indexDegree_eq, weightedTotalDegree, he, indexDegree_eq]
  simpa [Nat.mul_comm] using (hw (fun i => i.val)).le.trans (le_weightedTotalDegree _ hu)
end Euler50GeoLead
namespace Euler50GeoCover
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open P3 (K I node)
open Euler50Price (ActiveFits)
open K1_13 (Geom embed extend Row shape InBox atJet indexDegree jet OnFactor)
open K1_13_1 (anchorLead anchorLead_ne anchorLead_mul indexDegree_eq eval_anchorLead
  atJet_eq_anchorLead_of_top_zero)
open scoped BigOperators Polynomial
open K1_13_1 (coeff_flatten anchorLead_term index_bounds)
def activeDegree (f : Row 4) : ℕ :=
  MvPolynomial.weightedTotalDegree (![1, 2, 2, 2] : Fin 4 → ℕ) f
private theorem activeWeight_at (m : Fin 4 →₀ ℕ) :
    m.weight (![1, 2, 2, 2] : Fin 4 → ℕ) = m 0 + 2*m 1 + 2*m 2 + 2*m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, smul_eq_mul, Nat.mul_comm]
theorem activeFits_iff (f : Row 4) (K : ℕ) : ActiveFits f K ↔ activeDegree f ≤ K := by
  unfold ActiveFits activeDegree MvPolynomial.weightedTotalDegree
  rw [Finset.sup_le_iff]
  simp only [activeWeight_at]
section FactorCover
open MvPolynomial UniqueFactorizationMonoid
end FactorCover
end
end Euler50GeoCover

end Merged_Euler50GeoCover

-- merged module Final50GeoCover
section Merged_Final50GeoCover

set_option Elab.async true
namespace Final50GeoCover
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open P3 (K I node)
open Final50Price (TrueWeightLE anchorCutoff physicalDegree Fits  SmallFactor ActiveFits)
open K1_13 (Geom embed extend Row shape InBox atJet indexDegree jet OnFactor)
open K1_13_1 (anchorLead anchorLead_ne anchorLead_mul indexDegree_eq eval_anchorLead
  atJet_eq_anchorLead_of_top_zero)
open scoped BigOperators Polynomial
open K1_13_1 (coeff_flatten anchorLead_term index_bounds)

abbrev activeDegree := Euler50GeoCover.activeDegree

theorem activeFits_iff (f : Row 4) (K : ℕ) : ActiveFits f K ↔ activeDegree f ≤ K :=
  Euler50GeoCover.activeFits_iff f K



























section FactorCover
open MvPolynomial UniqueFactorizationMonoid
end FactorCover

end
end Final50GeoCover

end Merged_Final50GeoCover

-- merged module KoalaRetainedWitness
section Merged_KoalaRetainedWitness
set_option autoImplicit false
set_option Elab.async true
namespace KoalaRetainedCut
noncomputable section
open MvPolynomial
open K1_13 (Row Geom Shape shape InBox OrderAt atJet extend embed indexDegree)
open Final50Price (primaryBox primaryCutoff TrueWeightLE ActiveFits physicalDegree)
open P0_9_3_2 (translateTop topHasse topHasse_zero topHasse_coeff source_support sum_add_top total_add_top apply_add_top erase_top_add topHasse_order exact_hasse_not_dvd)
open scoped Polynomial BigOperators




























































































































































end
end KoalaRetainedCut

end Merged_KoalaRetainedWitness

-- merged module KoalaRetainedCover
section Merged_KoalaRetainedCover
set_option autoImplicit false
set_option Elab.async true
namespace KoalaRetainedCut
noncomputable section
open P3 (K)
open K1_13 (Geom Row shape topLead atJet jet extend OnFactor)
open K1_13_1 (anchorLead anchorLead_mul eval_anchorLead atJet_eq_anchorLead_of_top_zero)
open UniqueFactorizationMonoid MvPolynomial
open scoped Polynomial BigOperators
theorem anchor_factors {P : Row 4} (hP : P ≠ 0) :
    ∃ (n : ℕ) (f : Fin n → Row 4),
      (∀ i, Irreducible (f i) ∧ 0 < (shape (f i)).t ∧ f i ∣ P) ∧
      (∀ i j, i ≠ j → ¬ Associated (f i) (f j)) ∧ (∏ i, f i) ∣ P ∧
      ∀ S : (Polynomial Geom), atJet P S = 0 → atJet (anchorLead P) S = 0 ∨ ∃ i, OnFactor (f i) S := by
  classical
  let _ : StrongNormalizationMonoid (Row 4) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let A := normalizedFactors P
  let T := A.toFinset.filter fun q => 0 < (shape q).t
  let n := Fintype.card ↥T
  let e : Fin n ≃ ↥T := (Fintype.equivFin ↥T).symm
  let f : Fin n → Row 4 := fun i => (e i).val
  have hT (q) (hq : q ∈ T) : q ∈ A ∧ 0 < (shape q).t := by simpa [T] using hq
  have hfi (i : Fin n) : f i ∈ A ∧ 0 < (shape (f i)).t := hT _ (e i).property
  refine ⟨n,f,fun i => ⟨irreducible_of_normalized_factor _ (hfi i).1,(hfi i).2,
    dvd_of_mem_normalizedFactors (hfi i).1⟩,?_,?_,?_⟩
  · intro i j hij hassoc
    apply hij
    apply e.injective
    exact Subtype.ext (mem_normalizedFactors_eq_of_associated (hfi i).1 (hfi j).1 hassoc)
  · have heq : (∏ i, f i) = ∏ q ∈ T, q := by
      rw [show (∏ i, f i) = ∏ q : ↥T, q.val from e.prod_comp Subtype.val]
      exact Finset.prod_coe_sort T id
    rw [heq]
    exact ((Finset.prod_dvd_prod_of_subset T A.toFinset id (Finset.filter_subset _ _)).trans
      (Multiset.toFinset_prod_dvd_prod A)).trans (prod_normalizedFactors hP).dvd
  · intro S hz
    by_cases hg : atJet (anchorLead P) S = 0
    · exact Or.inl hg
    right
    have hSA : MvPolynomial.eval (jet S) A.prod = 0 := by
      have hdiv := _root_.map_dvd (MvPolynomial.eval (jet S)) (prod_normalizedFactors hP).symm.dvd
      change atJet P S ∣ MvPolynomial.eval (jet S) A.prod at hdiv
      rw [hz,zero_dvd_iff] at hdiv
      exact hdiv
    rw [map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hSA
    obtain ⟨q,hq,hqS⟩ := hSA
    have hqlead : atJet (anchorLead q) S ≠ 0 := by
      intro hzero
      obtain ⟨R,hR⟩ := dvd_of_mem_normalizedFactors hq
      apply hg
      rw [hR,anchorLead_mul,atJet,map_mul]
      exact mul_eq_zero_of_left hzero _
    have hqt : 0 < (shape q).t := by
      by_contra! h
      apply hqlead
      rw [← atJet_eq_anchorLead_of_top_zero q S (Nat.eq_zero_of_le_zero h)]
      exact hqS
    have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hq,hqt⟩
    let j := e.symm ⟨q,hqT⟩
    have hj : f j = q := congrArg Subtype.val (e.apply_symm_apply ⟨q,hqT⟩)
    exact ⟨j,by rw [hj,OnFactor,← eval_anchorLead]; exact ⟨hqS,hqlead⟩⟩
theorem topLead_off_lower {P f : Row 4} {S : (Polynomial Geom)} (h : f ∣ P)
    (hoff : atJet (anchorLead P) S ≠ 0) : topLead f S ≠ 0 := by
  obtain ⟨G,rfl⟩ := h
  rw [anchorLead_mul,atJet,map_mul] at hoff
  rw [← eval_anchorLead]
  exact left_ne_zero_of_mul hoff
theorem priority_pieces {n : ℕ} {P : Row 4} {f : Fin n → Row 4} (hdiv : ∀ i, f i ∣ P)
    {Γ : Finset K} (s : K → (Polynomial K)) (book : Finset K) (z : Finset (Fin n))
    (hbase : ∀ γ ∈ Γ, atJet (anchorLead P) (extend (s γ)) = 0 ∨ ∃ i, OnFactor (f i) (extend (s γ))) :
    ∃ (low : Finset K) (piece : Fin n → Finset K),
      low ⊆ Γ ∧ (∀ γ ∈ low, atJet (anchorLead P) (extend (s γ)) = 0) ∧
      (∀ i, piece i ⊆ Γ) ∧ (∀ i γ, γ ∈ piece i → γ ∉ book ∧ OnFactor (f i) (extend (s γ))) ∧
      (∀ i ∉ z, ∀ γ ∈ piece i, atJet (∏ j ∈ z, f j) (extend (s γ)) ≠ 0) ∧
      Γ.card ≤ book.card + low.card + ∑ i, (piece i).card := by
  classical
  let S (γ : K) := extend (s γ)
  let H := ∏ j ∈ z, f j
  let low := Γ.filter (fun γ => atJet (anchorLead P) (S γ)=0)
  let piece (i : Fin n) := Γ.filter (fun γ => γ∉book ∧ OnFactor (f i) (S γ) ∧
    (i∈z ∨ atJet H (S γ) ≠ 0))
  refine ⟨low,piece,Finset.filter_subset _ _,fun γ h => (Finset.mem_filter.mp h).2,
    fun i => Finset.filter_subset _ _,fun i _ h => ⟨(Finset.mem_filter.mp h).2.1,
      (Finset.mem_filter.mp h).2.2.1⟩,fun i hi _ h => (Finset.mem_filter.mp h).2.2.2.resolve_left hi,?_⟩
  have full : Γ ⊆ book ∪ low ∪ Finset.univ.biUnion piece := by
    intro γ hγ
    by_cases hb : γ∈book
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
    by_cases hg : atJet (anchorLead P) (S γ)=0
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,hg⟩))
    apply Finset.mem_union_right
    by_cases hH : atJet H (S γ)=0
    · have hp : ∏ j∈z, atJet (f j) (S γ) = 0 := by
        simpa only [H,atJet,map_prod] using hH
      obtain ⟨i,hi,hzero⟩ := Finset.prod_eq_zero_iff.mp hp
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨hγ,hb,⟨hzero,topLead_off_lower (hdiv i) hg⟩,Or.inl hi⟩⟩
    · obtain ⟨i,hon⟩ := (hbase γ hγ).resolve_left hg
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨hγ,hb,hon,Or.inr hH⟩⟩
  exact (Finset.card_le_card full).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le))
end
end KoalaRetainedCut

end Merged_KoalaRetainedCover

-- merged module R6960Low6960Inventory
section Merged_R6960Low6960Inventory
set_option Elab.async true
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Lower6960.Low
noncomputable section
open Finset Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open P3 (K I node)
open K1_13 (Geom extend Row Shape shape InBox atJet indexDegree OnFactor)
open K1_13_1 (anchorLead anchorLead_ne indexDegree_eq)
open Final50Price (ActiveFits)
open Final50GeoCover (activeDegree activeFits_iff)
open K1_13_1 (coeff_flatten anchorLead_term index_bounds)
open scoped BigOperators Polynomial Classical







































section FactorCover
open MvPolynomial UniqueFactorizationMonoid




































end FactorCover








































































end
end Lower6960.Low

end Merged_R6960Low6960Inventory

end Merged_R6960Low6960Inventory

-- merged module R6960Low6960Monotone
section Merged_R6960Low6960Monotone

-- merged module Final50FatReserve
section Merged_Final50FatReserve
open scoped BigOperators
set_option Elab.async true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Final50FatReserve
open K1_13 (Shape chart ceilDiv mixed32)
open K1_13_8 (Valid)
open K1_13_8_4 (TotalLE IndexFits mixed_mono_total)
open Final50Price (fatPrice linearChart taylorLength physicalDegree incidenceGap
  resultantBox commonBox fatOrder divisorOrder isolatedOrder)









































































































































































































































































end Final50FatReserve

end Merged_Final50FatReserve

-- merged module R6960Low6960RetainedFees
section Merged_R6960Low6960RetainedFees
noncomputable section
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Lower6960.Low
open Finset
open K1_13 (Shape chart ceilDiv mixed32 shape)
open K1_13_8 (Valid)

open K1_13_8_4 (TotalLE)
open scoped BigOperators Classical






















































































































































































































































































































































































































































end Lower6960.Low

end
end Merged_R6960Low6960RetainedFees

-- merged module R6960Low6960Width
section Merged_R6960Low6960Width

noncomputable section
set_option Elab.async true
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace Lower6960.Low
open Finset Polynomial
open P3 (K)
open K1_13 (Shape shape)
open K1_13_8 (Valid zeroShape)


open P3_6_8 (shapeSum shapeSum_empty shapeSum_valid_or_empty)
open scoped Classical BigOperators







































end Lower6960.Low

end
end Merged_R6960Low6960Width

-- merged module R6960Low6960Prices
section Merged_R6960Low6960Prices

set_option Elab.async true
namespace Low6960Prices
noncomputable section
open P3 (I K node)
open K1_13 (Geom extend Row Shape shape Fits InBox Contact chart liftedChart mixed32 ceilDiv atJet
  OnFactor FatEligible OrderAt indexDegree)
open scoped BigOperators Polynomial









































































































































































end
end Low6960Prices

end Merged_R6960Low6960Prices

-- merged module R6960Low6960Monotone
section Merged_R6960Low6960Monotone
set_option Elab.async true
section
namespace Low6960Monotone
open K1_13 (Shape InBox chart liftedChart mixed32 ceilDiv)
open K1_13_8_2 (Chamber mixed_mono)




























































































end Low6960Monotone
end

namespace Low6960Monotone
open K1_13 (Shape)






























end Low6960Monotone

end Merged_R6960Low6960Monotone

end Merged_R6960Low6960Monotone

-- merged module R6960Low6960SurfaceLinearFour
section Merged_R6960Low6960SurfaceLinearFour

-- merged module R6960Low6960SharedPrice
section Merged_R6960Low6960SharedPrice
set_option Elab.async true
set_option autoImplicit false
namespace Low6960SharedPrice
open K1_13 (Shape chart ceilDiv mixed32 shape OnFactor extend)


open scoped Polynomial













































































































































































end Low6960SharedPrice

end Merged_R6960Low6960SharedPrice

-- merged module R6960Low6960SurfaceLinearFour
section Merged_R6960Low6960SurfaceLinearFour
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Low6960SharedPrice
open K1_13 (Shape chart difference volume32)
open K1_13_8 (Valid)

open K1_13_8_2 (signedMixed signed_rotate signed_nonneg)








































end Low6960SharedPrice

end Merged_R6960Low6960SurfaceLinearFour

end Merged_R6960Low6960SurfaceLinearFour

end

-- merged module: R6960Low6960GeometryCut
section
set_option Elab.async true

-- merged module R6960Low6960FatPad
section Merged_R6960Low6960FatPad

set_option Elab.async true
section
namespace Low6960FatPad
noncomputable section
open Polynomial Finset
open P3 (K I node)



open K1_14_6 (occupancy)
open P0_10 (incidence_arithmetic)
open K1_13_6 (CurveSections SurfaceSections Pieces)
open ProximityPrize.Benchmark
open scoped BigOperators




























































































































end
end Low6960FatPad
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600
namespace Low6960FatPad
noncomputable section
open K1_13 K1_13_6 K1_13_6_3 K1_13_6_3_5 K1_13_6_3_5_3 MvPolynomial
open scoped Polynomial WithZero
attribute [local instance] MvPolynomial.gradedAlgebra
open K1_13_6_3_5_3 (tupleHeight_le_of_inclusion finsum_weighted cone_eval_jets jet_zero_nonzero)



































































































































end
end Low6960FatPad
end
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Low6960FatPad
noncomputable section
open MvPolynomial K1_13_6 K1_13_6_3 K1_13_6_3_5
attribute [local instance] MvPolynomial.gradedAlgebra






















































































end
end Low6960FatPad
end


end Merged_R6960Low6960FatPad

-- merged module R6960Low6960GeometryCut
section Merged_R6960Low6960GeometryCut

set_option Elab.async true
set_option autoImplicit true
section
namespace Low6960GeometryCut
noncomputable section
open Polynomial
open P3 (K)

open K1_13 (Geom Row Shape shape extend InBox OnFactor OrderAt chart mixed32)
open K1_13_6 (HighChart toGeneric markIdeal separant jetNumerator divisorIdeal cycleLength)





































end
end Low6960GeometryCut
end
section
namespace Low6960GeometryCut_1
noncomputable section
open Polynomial
open scoped Polynomial
open K1_13 (Row Geom Shape shape InBox extend atJet OnFactor)
open K1_13_6 (GeoJets CanonicalChart HighMark Invariant separant toGeneric
  markIdeal intersectionIdeal cycleLength)
open K1_13_6_1 (HasMark anchorBox tangentCut DerivativeWeight
  mem_markIdeal orderAt_vanishes tangentCut_vanishes)
open K1_13_6_1_3 (tangent_box anchor_fits derivative_fits)


open P0_9_6_1 (SurfaceCut canonicalChart)
open P0_9_6_1 (lowHasse chart_cut derivative_proper box_charge box_cutter_charge)














































open K1_13_7_1 (topAt topAt_coeff eval_topAt topView_separant)


































































































end
end Low6960GeometryCut_1
end
section
namespace Low6960GeometryCut_1
noncomputable section
open K1_13 (Row Shape shape InBox chart mixed32)
open K1_13_6 (GeoJets toGeneric intersectionIdeal cycleLength divisorIdeal separant)
open K1_13_6_1 (anchorBox DerivativeWeight CurveOnFactor sectionDegree)
open K1_13_6_1_4 (FullChamber pair_dimension curve_of_proper_cut surfaceDegree)
open K1_13_7_1 (toGeneric_fits proper_generic shape_chamber)


open P0_9_6_1 (SurfaceCut)
open scoped BigOperators
open P0_9_6_1_1 (proper_divisor additive_sections weighted_pair full_chart full_plus chamber_scale full_scale supported_charge sum_biUnion_bound toGeneric_ne_zero)




















































































































































end
end Low6960GeometryCut_1
end
section
namespace Low6960GeometryCut_1
noncomputable section
open Polynomial
open P3 (K)

open K1_13 (InBox chart extend shape atJet)
open K1_13_6 (CanonicalChart CurveSections evalGeneric markIdeal separant)
open K1_13_6_1 (CurveOnFactor anchorBox sectionDegree mem_markIdeal)
open K1_13_6_1_5 (coordinate_cut)
open K1_13_7 (RegularAt)
open K1_13_7_1 (Chamber GeoFits derivative_in_box shape_chamber toGeneric_fits)
open P0_9_6_1_2 (exists_value_cut)
open P0_9_6_1_2 (count_points count_marks chart_has_simplex)




































































end
end Low6960GeometryCut_1
end
namespace Low6960GeometryCut


end Low6960GeometryCut

section
namespace Low6960GeometryCut
noncomputable section
open Polynomial
open P3 (K)


open K1_13 (Row Shape Geom extend atJet shape ceilDiv)
open K1_13_6 (Pieces toGeneric
  separant jetNumerator HighMark divisorIdeal cycleLength eval_jetNumerator)
open K1_13_6_1 (mem_markIdeal mark_curve)
open scoped BigOperators

































































































































































































end
end Low6960GeometryCut
end
section
namespace Low6960GeometryCut_1
noncomputable section
open P3 (K)


open K1_13 (Row shape extend chart atJet)
open K1_13_6 (Pieces GeoJets CurveSections HighMark intersectionIdeal markIdeal)
open K1_13_6_1 (HasMark anchorBox sectionDegree mark_surface mark_curve)
open P0_9_6_1 (SurfaceCut canonicalChart)
open scoped BigOperators






































































































end
end Low6960GeometryCut_1
end
section
namespace Low6960GeometryCut_2
noncomputable section
open Polynomial
open P3 (K)


open K1_13 (Row Shape Geom shape extend chart liftedChart mixed32)
open K1_13_6 (GeoJets GeoField toGeneric intersectionIdeal cycleLength CanonicalChart
  Invariant separant divisorIdeal partialFlow)
open K1_13_6_2 (JetPoint GeoJets5 actualPoint Box4 Box5 graphBox)
open scoped BigOperators














namespace Branch



























end Branch
































end
end Low6960GeometryCut_2
end
section
namespace Low6960GeometryCut_2
noncomputable section
open Polynomial


open K1_13 (Geom Row Shape shape InBox atJet jet indexDegree)
open K1_13_1 (indexDegree_eq)
open K1_13_6 (GeoJets GenericField GeoField genericCoeffs toGeneric separant)
open K1_13_6_2 (JetPoint GeoJets5 actualPoint)
open scoped BigOperators


















namespace Branch
variable {f Q : Row 4} {l : ℕ}






























































end Branch

















end
end Low6960GeometryCut_2
end
section
namespace Low6960GeometryCut_2
noncomputable section
open Polynomial MvPolynomial
open P3 (K)

open K1_13 (Row Shape Geom InBox embed extend shape chart atJet jet)
open K1_13_6 (GeoJets GeoField GenericField genericCoeffs evalGeneric toGeneric
  separant jetNumerator eval_jetNumerator)
open K1_13_6_2_1 (jet_fits oldBox_of_fits three_weights separant_pow_bound jet_bound)
open K1_13_7_1 (Chamber GeoFits shape_chamber weight_X_le weight_const_mul_le)
open scoped BigOperators
local notation "W" => MvPolynomial.weightedTotalDegree

























































































































































































end
end Low6960GeometryCut_2
end
section
namespace Low6960GeometryCut_2
noncomputable section
open Polynomial
open P3 (K)


open K1_13 (Row Shape shape extend embed InBox chart liftedChart)
open K1_13_6 (Pieces CurveSections)
open K1_13_6_2 (JetPoint actualPoint actualPoint_injective Demand maximal_demand Box4 Box5 graphBox)
open scoped BigOperators


























































































































































end
end Low6960GeometryCut_2
end
section
namespace Low6960GeometryCut_2_1
noncomputable section
open Polynomial MvPolynomial


open K1_13 (Geom Row Shape InBox shape indexDegree liftedChart)
open K1_13_1 (indexDegree_eq)
open K1_13_6 (GeoJets GeoField genericCoeffs toGeneric separant partialFlow jetNumerator)
open K1_13_6_2 (GeoJets5 Box5 graphBox)
open K1_13_6_2_2 (lift4 generic5 rawGraph numerator denominator padded)
open K1_13_6_2_2_2 (Chart incl S invS S_mul_invS negQuarter q constants W
  graphMap graphMap_lift graphMap_X_last)
open scoped BigOperators
open K1_13_6_2_2_2 (compare_numerators)
open K1_13_6_2_2_1 (support_bounds topWeight fifthWeight box_of_weights)
variable {f Q : Row 4} {l : ℕ}




























































local notation "wtDegree" => MvPolynomial.weightedTotalDegree














































































end
end Low6960GeometryCut_2_1
end
section
namespace Low6960GeometryCut_2_1
noncomputable section
open Polynomial
open P3 (K)


open K1_13 (Geom Row embed extend atJet jet)
open K1_13_6 (GeoField genericCoeffs toGeneric separant jetNumerator eval_jetNumerator)
open K1_13_6_2 (JetPoint GeoJets5 actualPoint)
open K1_13_6_2_2 (lift4 generic5 numerator denominator padded padded_last)
open scoped BigOperators
open K1_13_6_2_2 (ordinary ordinary_eq_hasse const centre taylorScalar factorial_ne_zero box_C_mul box_sum box_sub)
variable {f Q : Row 4} {l : ℕ}













































































































































end
end Low6960GeometryCut_2_1
end
section
namespace Low6960GeometryCut_2_2
noncomputable section



open K1_13 (Row Shape shape chart mixed32 volume32 difference)
open K1_13_6 (GeoJets GeoField toGeneric divisorIdeal cycleLength intersectionIdeal separant)
open K1_13_6_2 (JetPoint Box4)
open K1_13_6_2_3 (ChamberBox dimension capCoeff polarize mixedDegree localWeight pointIdeal
  chart_box generic_box regular_cut cut_dimension dimension_bot pair_regular intersection_eq
  surface_dimension weight_cast weight_pos point_injective point_prime point_degree point_proper_section)
open scoped BigOperators





























































































































































































































































end
end Low6960GeometryCut_2_2
end
section
namespace Low6960GeometryCut_2_3
noncomputable section


open K1_13 (Shape liftedChart)
open K1_13_6 (GeoJets)
open K1_13_6_2 (GeoJets5 graphBox)
open K1_13_6_2_4 (Boxes)








end
end Low6960GeometryCut_2_3
end
section
namespace Low6960GeometryCut_2_3
noncomputable section


open K1_13 (Shape liftedChart mixed32)
open K1_13_6 (GeoField)
open K1_13_6_2 (graphBox)
open K1_13_6_2_4 (Boxes Chamber Allowed Admissible allowed_coordinate
  mixedDegree diagonalExponents)
open K1_13_6_2_4_3 (volumeProduct sumCap diagonal)
open MvPolynomial
open scoped BigOperators
open K1_13_6_2_4 (chart_chamber)
open K1_13_6_2_4_3 (diagonal_coeff)
open K1_13_6_2_4_3 (alt alt_insert alt_empty capDiff five_differences signed4_le)
























































end
end Low6960GeometryCut_2_3
end
section
namespace Low6960GeometryCut_2_3
noncomputable section

open K1_13_6 (GeoJets)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (oldEmbedding)





















































end
end Low6960GeometryCut_2_3
end
section
namespace Low6960GeometryCut_2_3
noncomputable section


open P0_9_6_2_3 (cylinder_comparison cycle_comparison divisor_comparison proper_cut_comparison)
open K1_13 (Row Shape shape InBox)
open K1_13_6 (GeoJets GeoField toGeneric intersectionIdeal cycleLength)
open K1_13_6_2 (JetPoint GeoJets5 Box5)
open K1_13_6_2_4 (Admissible Chamber Component DimLE DivisorBound OfDim LengthAt
  ambient_dim cylinder cylinder_injective dim_le_after_section mixedDegree oldEmbedding
  old_section_box point_bound pointIdeal sectionIdeal)
open scoped BigOperators















































































































































































end
end Low6960GeometryCut_2_3
end
section
namespace Low6960GeometryCut_2_3_1
noncomputable section


open K1_13_6 (GeoField GeoJets partialFlow toGeneric)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim cylinder oldEmbedding one_le_length sectionIdeal)
open K1_13_6_2_4_5 (four_ne_zero substituteLast substituteLast_old)
open K1_13_6_2_4_5 (dim_after_proper_cut)










































































































































end
end Low6960GeometryCut_2_3_1
end
section
namespace Low6960GeometryCut_2_3_2
noncomputable section



open K1_13_6 (GeoField GeoJets toGeneric partialFlow divisorIdeal cycleLength)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_3 (localWeight weight_cast weight_pos)
open K1_13_6_2_4 (OfDim LengthAt sectionIdeal oldEmbedding)
open K1_13_6_2_4_5 (four_ne_zero)
open K1_13_6_2_4_5 (length_le_of_surjection dim_after_proper_cut)






































































































































































































































end
end Low6960GeometryCut_2_3_2
end
section
set_option autoImplicit false
namespace Low6960GeometryCut_3
noncomputable section
open K1_13 (Row)
open K1_13_6 (toGeneric divisorIdeal cycleLength)
open K1_13_6_3 (CoeffIdeal JetIdeal)







end
end Low6960GeometryCut_3
end
section
set_option autoImplicit false
namespace Low6960GeometryCut_3
noncomputable section
open K1_13 K1_13_6 MvPolynomial
open P0_9_6_3 (iterate_separant_degree jetNumerator_degree)












end
end Low6960GeometryCut_3
end
section
set_option autoImplicit false
namespace Low6960GeometryCut_3
noncomputable section
open K1_13 K1_13_6
open K1_13_6_3 (JetIdeal)
open K1_13_6_3_1
attribute [local instance] MvPolynomial.algebraMvPolynomial
open P0_9_6_3 (flat_sepToGeo map_eq_maximal_of_length_one step_in_sep sep_sq_dvd_jet nonvanishing_of_simple_cut stable_of_simple_cut)



















































































end
end Low6960GeometryCut_3
end
section
set_option autoImplicit false
namespace Low6960GeometryCut_3
noncomputable section
open K1_13 K1_13_6
open K1_13_6_3 (JetIdeal dimension cycleWeight)
open K1_13_6_3_6 MvPolynomial
open P0_9_6_3 (CutCycle)
open scoped BigOperators
open P0_9_6_2_3 (geometric_regular)
open P0_9_6_3 (coefficient_budget)




































































































end
end Low6960GeometryCut_3
end
section
set_option autoImplicit false
namespace Low6960GeometryCut_3
noncomputable section
open K1_13 K1_13_6 K1_13_6_3 MvPolynomial
open scoped Polynomial
open P0_9_6_3 (fresh_prime fresh_birational dim_fresh_of_recovery dim_lt_of_prime_lt)

































































end
end Low6960GeometryCut_3
end
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Low6960GeometryCut_3
noncomputable section
open K1 K1_13 K1_13_6 Polynomial MvPolynomial
open K1_13_6_3

open P0_9_6_3 (freshImage_injective)
open P0_9_6_3 (curve_degree markPoint_inj canonical_unique cycleWeight_ge surface_sum)
open scoped BigOperators















































































































































































































































end
end Low6960GeometryCut_3
end
section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Low6960GeometryCut_3_1
noncomputable section
open K1_13 K1_13_6 K1_13_6_3 K1_13_6_3_2 Polynomial




















open P0_9_6_3_1 (iterate_zero_of_le differentialTaylor_degree rowAt_eval initial_dividedIterate chartTaylor_toComponent)









































































end
end Low6960GeometryCut_3_1
end
namespace Low6960GeometryCut_3_2

end Low6960GeometryCut_3_2

namespace Low6960GeometryCut















end Low6960GeometryCut


end Merged_R6960Low6960GeometryCut

end
