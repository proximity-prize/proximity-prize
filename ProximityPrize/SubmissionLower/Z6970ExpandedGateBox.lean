import ProximityPrize.SubmissionLower.Z6970ExpandedAmbientCore
import ProximityPrize.SubmissionLower.Z6970ExpandedCappedArithmetic

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

namespace ExpandedGateBox6970

open K1_13_6 (GenericField)
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open ExpandedColumns6970 (jetColumns jetExponents)
open MvPolynomial Finset
open ExpandedLayerBank6970 (ambient)

def fitsBox (b j t : ℕ) (m : JetExp) : Prop :=
  m.weight gradeWeight ≤ b ∧ m.weight oldWeight ≤ j ∧ m 3 ≤ t

noncomputable instance (b j t : ℕ) (m : JetExp) : Decidable (fitsBox b j t m) := by
  unfold fitsBox; infer_instance

noncomputable def ambCount (b j t : ℕ) : ℕ := (jetColumns.filter (fitsBox b j t)).card




end ExpandedGateBox6970

namespace ExpandedExactAmbient6970
open K1_13_2_2 (JetExp oldWeight gradeWeight mem_cumulativeColumns)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open ExpandedColumns6970 (jetColumns sumGrade sumOld gradeCap)
open Low6969GateCell (cappedN capped_eq sumUpTo sumUpTo_eq)
open scoped BigOperators

def bound (b : ℕ) : ℕ := min 4025 (b+1)
end ExpandedExactAmbient6970
