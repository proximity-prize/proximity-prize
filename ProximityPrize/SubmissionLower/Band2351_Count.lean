import ProximityPrize.SubmissionLower.Band2351_NearModel
import ProximityPrize.SubmissionLower.MasterBridge6977
import ProximityPrize.SubmissionLower.Far6978Chart

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6976.Band2351

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

/-- Transition window at agreement 179662. -/
theorem count {u del} (M : P1.ModelAt 33911 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179662 M Γ) (lo : 2371 ≤ M.overhead) (hi : M.overhead ≤ 2428) :
    Γ.card ≤ 274800650880719608 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6978PoleChart.of_family M (Koala6977.Closing.liftFamily77 F)
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact NearModel.count F Crt (by omega) (by omega) safe nodes res

/-- Transition window using the previous, tighter budget. -/
theorem count_window {u del} (M : P1.ModelAt 33911 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179662 M Γ) (lo : 2371 ≤ M.overhead) (hi : M.overhead ≤ 2428) :
    Γ.card ≤ 274800650880719608 :=
  count M Γ F lo hi

end Koala6976.Band2351

theorem Koala6977.Closing.band2371_checked : Koala6977.Closing.Band2371Window := by
  intro u D M Γ F lo hi
  exact (Koala6976.Band2351.count M Γ F lo hi).trans (by decide)
