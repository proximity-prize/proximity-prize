import ProximityPrize.SubmissionLower.Band2581_NearModel
import ProximityPrize.SubmissionLower.Far6978Chart

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6978.Band2581

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

/-- **UNCONDITIONAL `[2581, 2733]` WINDOW-BUDGET COUNT THEOREM (`A = 179,662`, `H = 33,911`):**
Closes all 153 heights `2581 ≤ M.overhead ≤ 2733` with `Γ.card ≤ 274,800,895,911,959,403`
(internal bound `274,798,000,000,000,000`), using `Far6978PoleChart` (ZERO `Z6969Pack0724`!),
1 single profile `p0_raw`, 1 single book `b2950`, and 100% pure-Early rescue. -/
theorem count_window {u del} (M : P1.ModelAt 33911 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179662 M Γ) (lo : 2581 ≤ M.overhead) (hi : M.overhead ≤ 2733) :
    Γ.card ≤ 274800895911959403 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6978PoleChart.of_family M F
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact (NearModel.count F Crt (by omega) (by omega) safe nodes res).trans (by decide)

/-- **UNCONDITIONAL `[2581, 2733]` PROTOCOL-CLAIM COUNT THEOREM (`A = 179,662`, `H = 33,911`):**
Closes all 153 heights `2581 ≤ M.overhead ≤ 2733` with `Γ.card ≤ 274,906,527,814,426,447`. -/
theorem count {u del} (M : P1.ModelAt 33911 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179662 M Γ) (lo : 2581 ≤ M.overhead) (hi : M.overhead ≤ 2733) :
    Γ.card ≤ 274906527814426447 :=
  (count_window M Γ F lo hi).trans (by decide)

end Koala6978.Band2581
