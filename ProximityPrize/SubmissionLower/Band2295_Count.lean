import ProximityPrize.SubmissionLower.Band2295_NearModel
import ProximityPrize.SubmissionLower.Z6969Pack0724

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6971.Band2295

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

/-- **UNCONDITIONAL `[2295, 2325]` COUNT THEOREM (`A = 179,720`, `H = 33,775`):**
Closes all 31 heights `2295 ≤ M.overhead ≤ 2325` with `Γ.card ≤ 274,817,704,529,640,950`
using the 5-helper ladder (`Band2295_Helper5` / `Band2295_Wide`), 29-book Ordinary-Claim
merge family (`Band2295_OrdinaryClaim` / `Band2295_MergeBook` / `Band2295_MergeBookExtra`),
Order-2 `s = 1..28` tail (`Band2295_Order2Tail`), and 2,910 kernel-verified rescue specs
(`Band2295_NearModel`). Standard axioms only (`[propext, Classical.choice, Quot.sound]`). -/
theorem count {u del} (M : P1.ModelAt 33775 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179720 M Γ) (lo : 2295 ≤ M.overhead) (hi : M.overhead ≤ 2325) :
    Γ.card ≤ 274817704529640950 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6969PoleChart.of_family M F
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact NearModel.count F Crt (by omega) (by omega) safe nodes res

end Koala6971.Band2295
