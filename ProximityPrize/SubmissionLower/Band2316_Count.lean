import ProximityPrize.SubmissionLower.Band2316_NearModel
import ProximityPrize.SubmissionLower.Z6969Pack0724

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6972.Band2316

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

/-- **UNCONDITIONAL `[2316, 2350]` WINDOW-BUDGET COUNT THEOREM (`A = 179,711`, `H = 33,793`):**
Closes all 35 heights `2316 ≤ M.overhead ≤ 2350` with the tight window budget
`Γ.card ≤ 274,811,037,796,760,386` (`MasterBridge6972.windowBudget 2316`), using the 5-helper
ladder (`Band2316_Helper5` / `Band2316_Wide`), 5-book Ordinary-Claim merge family (`Band2316_Books`),
shared Order-2 `s = 1..30` tail (`Order2_6972`), and 1,603 kernel-verified rescue specs
(`Band2316_NearModel`). Standard axioms only (`[propext, Classical.choice, Quot.sound]`). -/
theorem count_window {u del} (M : P1.ModelAt 33793 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179711 M Γ) (lo : 2316 ≤ M.overhead) (hi : M.overhead ≤ 2350) :
    Γ.card ≤ 274811037796760386 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6969PoleChart.of_family M F
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact NearModel.count F Crt (by omega) (by omega) safe nodes res

/-- **UNCONDITIONAL `[2316, 2350]` PROTOCOL-CLAIM COUNT THEOREM (`A = 179,711`, `H = 33,793`):**
Closes all 35 heights `2316 ≤ M.overhead ≤ 2350` with `Γ.card ≤ 274,812,256,383,499,405`. -/
theorem count {u del} (M : P1.ModelAt 33793 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179711 M Γ) (lo : 2316 ≤ M.overhead) (hi : M.overhead ≤ 2350) :
    Γ.card ≤ 274812256383499405 :=
  (count_window M Γ F lo hi).trans (by decide)

end Koala6972.Band2316
