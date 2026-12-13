import ProximityPrize.SubmissionLower.Band78A1_NearModel
import ProximityPrize.SubmissionLower.Far6978Chart

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6978.Band78A1

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

theorem count_window {u del} (M : P1.ModelAt 33911 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179652 M Γ) (lo : 2325 ≤ M.overhead) (hi : M.overhead ≤ 2328) :
    Γ.card ≤ 274800623181535979 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6978PoleChart.of_family M F
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact NearModel.count F Crt (by omega) (by omega) safe nodes res

theorem count {u del} (M : P1.ModelAt 33911 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179652 M Γ) (lo : 2325 ≤ M.overhead) (hi : M.overhead ≤ 2328) :
    Γ.card ≤ 274906527814426447 :=
  (count_window M Γ F lo hi).trans (by decide)

end Koala6978.Band78A1
