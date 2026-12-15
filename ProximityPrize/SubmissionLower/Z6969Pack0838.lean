import ProximityPrize.SubmissionLower.Z6970ExpandedRankBudget
import ProximityPrize.SubmissionLower.Z6970H2307AllocWeight
import ProximityPrize.SubmissionLower.Z6969Pack0837
import ProximityPrize.SubmissionLower.Z6969Pack0836
import ProximityPrize.SubmissionLower.AnchorNinth82190
import ProximityPrize.SubmissionLower.Z6969Pack0832

set_option Elab.async false

-- Source: ProximityPrize.SubmissionLower.Low6969SharedCycleFour
section Z6969Source2292
set_option autoImplicit true
set_option Elab.async false

namespace Low6969SharedCycleFour
noncomputable section
open Low6969Prices (SmallFactor primaryBox taylorLength)
open Low6969GeometryCut (membershipTest)
open Low6969GeometryCut_2 (Branch Slice4 budget4)
open K1_13 (Row Shape shape InBox chart mixed32 volume32 difference)
open K1_13_6 (GeoJets GeoField toGeneric divisorIdeal cycleLength intersectionIdeal separant)
open K1_13_6_2 (JetPoint Box4)
open K1_13_6_2_3 (ChamberBox dimension capCoeff polarize mixedDegree localWeight pointIdeal
  chart_box generic_box regular_cut cut_dimension dimension_bot pair_regular intersection_eq
  surface_dimension weight_cast weight_pos point_injective point_prime point_degree point_proper_section)
open scoped BigOperators
open Low6969GeometryCut_2_2 (surface_slice_sum ambient_degree)

end
end Low6969SharedCycleFour
end Z6969Source2292

-- Source: ProximityPrize.SubmissionLower.Low6969RetainedWitness
section Z6969Source2293
set_option autoImplicit true
set_option Elab.async false
set_option autoImplicit false
set_option Elab.async false
namespace Low6969RetainedCut
noncomputable section
open KoalaRetainedCut (orderAt_off_quotient)
open MvPolynomial
open K1_13 (Row Geom Shape shape InBox OrderAt atJet extend embed indexDegree)
open Low6969Prices (primaryBox primaryCutoff TrueWeightLE ActiveFits physicalDegree)
open P0_9_3_2 (translateTop topHasse topHasse_zero topHasse_coeff source_support sum_add_top total_add_top apply_add_top erase_top_add topHasse_order exact_hasse_not_dvd)
open scoped Polynomial BigOperators
end
end Low6969RetainedCut
end Z6969Source2293

-- Source: ProximityPrize.SubmissionLower.Low6969RetainedAssembly
section Z6969Source2294
set_option autoImplicit true
set_option Elab.async false

-- merged module R6960Low6969SharedCycleLegacy
section Merged_R6960Low6969SharedCycleLegacy
set_option Elab.async false

namespace Low6969SharedCycleLegacy
noncomputable section
open Low6969Prices (SmallFactor primaryBox taylorLength)
open Low6969GeometryCut_2 (Branch Slice5 budget5)
open P0_9_6_2_3 (cylinder_comparison cycle_comparison divisor_comparison proper_cut_comparison)
open K1_13 (Row Shape shape InBox liftedChart)
open K1_13_6 (GeoJets GeoField toGeneric intersectionIdeal cycleLength)
open K1_13_6_2 (JetPoint GeoJets5 Box5 graphBox)
open K1_13_6_2_4 (Admissible Chamber Component DimLE DivisorBound OfDim LengthAt
  ambient_dim cylinder cylinder_injective dim_le_after_section mixedDegree oldEmbedding
  old_section_box point_bound pointIdeal sectionIdeal)
open scoped BigOperators
open Low6969GeometryCut_2_3 (boxes graphLift last_caps boxes_admissible chart_index_eq
  graphLift_same_chart membership_same_chart graphLift_comap member_proper_on_graph ambient_budget)
open Low6969GeometryCut_2_3 (bound_marks)

end
end Low6969SharedCycleLegacy

end Merged_R6960Low6969SharedCycleLegacy

-- merged module R6960Low6969SharedTally
section Merged_R6960Low6969SharedTally

set_option Elab.async false
namespace Low6969SharedTally
noncomputable section

open P3 (K)
open K1_13 (Row extend embed chart liftedChart shape)
open K1_13_6 (GeoJets Pieces CurveSections toGeneric)
open K1_13_6_2 (JetPoint actualPoint actualPoint_injective Demand maximal_demand Box4 Box5 graphBox)
open Low6969GeometryCut (CutInput)
open Low6969GeometryCut_2 (Branch Chart4 Chart5 Slice4 Slice5 chart4)
open Low6969ActiveCycle (Chart Section Slice)
open Low6969Prices (taylorLength)
open scoped Polynomial BigOperators

def hasBranch (f Q : Row 4) (l : ℕ) (S : Set (Ideal GeoJets)) (g : (Polynomial K1_13.Geom)) : Prop :=
  ∃ b : Branch f Q l, b.surface ∈ S ∧ b.Contains (actualPoint g)

structure Data (Γ : Finset K) (s : K→(Polynomial K)) (f Q : Row 4) (l : ℕ)
    (S : Set (Ideal GeoJets)) where
  branches : Finset (Branch f Q l)
  allowed : ∀ b∈branches, b.surface∈S
  labels : Branch f Q l → Finset K
  label_sub : ∀ b, labels b ⊆ Γ
  label_on : ∀ b γ, γ∈labels b → b.Contains (actualPoint (extend (s γ)))
  demanded : Branch f Q l → Finset K
  demand_sub : ∀ b, demanded b ⊆ labels b
  demand_simple : ∀ b, b.Simple → demanded b=labels b
  demand_multiple : ∀ b∈branches, ¬b.Simple → 0<(demanded b).card ∧
    CurveSections (labels b) s (demanded b).card ∧ Demand (labels b) s (demanded b)
  covered : ∀ γ∈Γ, hasBranch f Q l S (extend (s γ)) → ∃ b∈branches, γ∈labels b

private def point {s : K→(Polynomial K)} (γ : K) : JetPoint := actualPoint (extend (s γ))

variable {Γ : Finset K} {s : K→(Polynomial K)} {f Q : Row 4} {l : ℕ} {S : Set (Ideal GeoJets)}

end
end Low6969SharedTally

end Merged_R6960Low6969SharedTally

-- merged module R6960Low6969RetainedGeometry
section Merged_R6960Low6969RetainedGeometry

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace Low6969RetainedCut
noncomputable section

open P3 (K I)
open K1_13 (Row Shape InBox shape mixed32 chart)
open Low6969Prices (Messages tiltedFits tiltedSurface taylorLength)
open Low6969GeometryCut (CutInput MixedBound)
open Low6969GeometryCut (chargedPrice assemble_charge continued_bound)
open Low6969ActiveCycle (mixed)
open scoped Polynomial BigOperators

variable {w : I → K} {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ}

end
end Low6969RetainedCut

end Merged_R6960Low6969RetainedGeometry

-- merged module R6960Low6969RetainedAssembly
section Merged_R6960Low6969RetainedAssembly

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
namespace Low6969RetainedCut
noncomputable section

open P3 (I K)
open K1_13 (Geom Row Shape shape InBox OrderAt atJet extend)
open Low6969Prices (primaryBox primaryCutoff TrueWeightLE ActiveFits SmallFactor Messages
  tiltedFits tiltedSurface physicalPrice ProperCut)
open scoped Polynomial BigOperators

end
end Low6969RetainedCut

end Merged_R6960Low6969RetainedAssembly
end Z6969Source2294

-- Source: ProximityPrize.SubmissionLower.Low6969AllocWeight
section Z6969Source2295
set_option autoImplicit true
set_option Elab.async false

/-! Low-side copy of `KoalaAllocationWeight` for the 69.61 box (142, 58, 15): full charge from index 56, denominator 374. -/

end Z6969Source2295
