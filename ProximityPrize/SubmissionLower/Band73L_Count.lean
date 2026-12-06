import ProximityPrize.SubmissionLower.Band73L_NearModel
import ProximityPrize.SubmissionLower.Z6969Pack0724_73

namespace LowBand

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6973.Band73L

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

/-- **LOW transition band `[2271, 2291]` (`A = 179,701`, `H = 33,813`)**: all 21 heights
`2271 ≤ M.overhead ≤ 2291` against `windowBudget 2271 = 274,812,037,902,252,315`.
Class-split + Theorem D + Theorem E prefixes with lowered credits (`Band73L_RootAll0..9`), 24 books
(`Band73L_Books0..2Claim`), 29-grade terminal table at U = 391000, Order-2 seed cap 35, split3 class stages,
rescue plans/tables of C21-C (variant A), Case I-2 witness trees regenerated on the exact port
(research/c21/tail/gen21.py).  Standard axioms only. -/
theorem count {u del} (M : P1.ModelAt 33813 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179701 M Γ) (lo : 2271 ≤ M.overhead) (hi : M.overhead ≤ 2291) :
    Γ.card ≤ 274812037902252315 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6969PoleChart.of_family M F
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact Koala6972.Band2283.NearModel.count F Crt (by omega) (by omega) safe nodes res

end Koala6973.Band73L

end LowBand
