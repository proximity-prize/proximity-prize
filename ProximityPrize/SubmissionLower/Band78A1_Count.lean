import ProximityPrize.SubmissionLower.Band78A1_NearModel
import ProximityPrize.SubmissionLower.Far6978Chart

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

/- Target statement for the band retarget (decision (a)): agreement 179594 on overhead [2400, 2500].
RescueSrc cannot cover h = 2399 at 179594 (25 sources fail, see rs594_fail2399.txt), so the mid side must reach 2399, i.e. split at 2399 instead of 2398; Link08@179594 covers 2501.. . It builds once Band78A1_NearModel.count
is retargeted to `Far6969RescueGeometry594.Family`, lo 2400 and hi 2500. The `count_window` cap
274788260000000000 sits 2.97e13 below the split budget 274817969830805980. Extra band costs from
A = 179594 / d = 133571 must fit in that headroom (Affine81 already uses up to 7.73e12). -/

namespace Koala6978.Band78A1

open K1 (K I)
open K1_14_1 (poleProduct nodeL)
open Polynomial

theorem count_window {u del} (M : P1.ModelAt 34007 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179594 M Γ) (lo : 2400 ≤ M.overhead) (hi : M.overhead ≤ 2500) :
    Γ.card ≤ 274788260000000000 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6978PoleChart.of_family M F
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  exact NearModel.count F Crt (by omega) (by omega) safe nodes res

theorem count {u del} (M : P1.ModelAt 34007 u del) (Γ : Finset K)
    (F : P1.FamilyAt 179594 M Γ) (lo : 2400 ≤ M.overhead) (hi : M.overhead ≤ 2500) :
    Γ.card ≤ 274906505968848007 :=
  (count_window M Γ F lo hi).trans (by decide)

end Koala6978.Band78A1
