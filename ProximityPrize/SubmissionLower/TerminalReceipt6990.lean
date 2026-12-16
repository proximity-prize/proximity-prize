import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.AxisCost89
import ProximityPrize.SubmissionLower.Band78_OrdCoreS2

/-!
Terminal axis allowance and invoice for the six-class all-affine estimate.
Adapted from gunjoh001's Apache-2.0 public submission
8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The invoice and the two-axis
arithmetic are the independent campaign replay in audit186.txt.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.TerminalReceipt6990
noncomputable section

open Finset
open K1_14 (Jet Shape)
open K1_14_2 (Ambient)
open K1_14_2_2 (orderOn)
open K1_14_3 (NoMovingCommon)
open Koala6978.ShaveS2Core (axisLength)
open Layer89 (Stage)
open Layer89.Ax (Fit wid priced primary)
open scoped Classical

def axisCap : ℕ := 6705

abbrev freeShape : Shape := ⟨0,4280,950,14924⟩
abbrev helperShape : Shape := ⟨0,5105,1121,81298⟩

/-- This uses only the primary helper contact, so there is no need for a
positive additional tier at the revised reserve. -/
theorem axis_bound {S : Finset (Ideal Ambient)} {P H : Jet} (k : Fin 2)
    (st : Stage S P helperShape) (nz : P ≠ 0)
    (width : wid P k ≤ freeShape.U) (slope : P.natDegree ≤ freeShape.J)
    (safe : NoMovingCommon P H) (fit : Fit H helperShape k)
    (free : ∀ J ∈ S, orderOn J P 226)
    (helper : ∀ J ∈ S, orderOn J H 62) :
    (∑ J ∈ S, axisLength k J) ≤ axisCap := by
  refine priced (s := freeShape) st.live nz width slope 226 62 axisCap ⟨62,1,[]⟩
    (by decide) free (primary st nz (by decide) (by decide) safe fit helper) ?_ (by decide)
  simp

#print axioms axis_bound

end
end Koala6978.Band78A1.TerminalReceipt6990
