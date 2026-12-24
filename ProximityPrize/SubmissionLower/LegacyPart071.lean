-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart070

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
local notation "R" => MvPolynomial σ k
variable {T : Finset ι} {v c : ι → k}
theorem decompose {α A : Type*} [Fintype α] [DecidableEq α] [CommRing A]
    (T : Finset ι) (U V : ι → α → A) :
    (Matrix.of fun i j ↦ ∑ x ∈ T, U x i * V x j).det =
      ∑ f ∈ Fintype.piFinset (fun _ : α ↦ T),
        (Matrix.of fun i j ↦ U (f j) i).det * ∏ j, V (f j) j := by
  simp only [det_apply', of_apply]
  simp_rw [prod_univ_sum (fun _ : α ↦ T) (fun j x ↦ U x _ * V x j), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [prod_mul_distrib,mul_assoc]
end Koala73.Window
end
end
