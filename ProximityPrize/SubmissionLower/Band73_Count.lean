import ProximityPrize.SubmissionLower.Band73_NearModel
import ProximityPrize.SubmissionLower.Z6969Pack0724_73

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6973.Band73

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

/-- **UNCONDITIONAL `[2292, 2371]` PROTOCOL-CLAIM COUNT THEOREM (`A = 179,701`, `H = 33,813`):**
Closes all 80 heights `2292 ≤ M.overhead ≤ 2371` with the exact window budget
`Γ.card ≤ 274,812,061,340,023,078` (`MasterBridge6972.band2283Budget72`), using the 5-helper
ladder (`Band2283_Helper5` / `Band2283_Wide`), 106 wide profiles (`Band2283_WideProfiles0..9`),
39 locked 4-book merge plans (`Band2283_MergeBook`), shared Order-2 small-seed tail
(`Order2_6972Small`), 9,658 exact rescue plans (`Band2283_RescuePlans`), and certified
171-partition Case I-2 closure (`Band2283_CaseI2`). Standard axioms only. -/
theorem count {u del} (M : P1.ModelAt 33813 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179701 M Γ) (lo : 2292 ≤ M.overhead) (hi : M.overhead ≤ 2371) :
    Γ.card ≤ 274812061340023078 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6969PoleChart.of_family M F
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact Koala6972.Band2283.NearModel.count F Crt (by omega) (by omega) safe nodes res

end Koala6973.Band73
