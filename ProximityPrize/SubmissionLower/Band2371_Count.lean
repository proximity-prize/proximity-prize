import ProximityPrize.SubmissionLower.Band2371_NearModel
import ProximityPrize.SubmissionLower.Far6978Chart

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6977.Band2371

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

/-- **UNCONDITIONAL `[2371, 2428]` HARD-TRANSITION COUNT THEOREM (`A = 179,662`, `H = 33,911`):**
Closes all 58 heights `2371 ≤ M.overhead ≤ 2428` with `Γ.card ≤ 274,800,672,187,783,938`
(exact `Koala6977.Closing.Band2371Window`), using `Far6978PoleChart` (standalone pole chart),
125 v3-fast profiles, 18 books, and certified witness-guided Case I-2 closure across all 171
partitions. -/
theorem count {u del} (M : P1.ModelAt 33911 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179662 M Γ) (lo : 2371 ≤ M.overhead) (hi : M.overhead ≤ 2428) :
    Γ.card ≤ 274800672187783938 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6978PoleChart.of_family M F
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact NearModel.count F Crt (by omega) (by omega) safe nodes res

/-- Alias matching the `count_window` naming convention of `Band2429` / `Band2581`. -/
theorem count_window {u del} (M : P1.ModelAt 33911 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179662 M Γ) (lo : 2371 ≤ M.overhead) (hi : M.overhead ≤ 2428) :
    Γ.card ≤ 274800672187783938 :=
  count M Γ F lo hi

end Koala6977.Band2371
