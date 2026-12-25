import ProximityPrize.SubmissionLower.ScalarJointRows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
open Aster71
namespace Scalar7106.Contact.JointSeed
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 10 then
    loop (fun c => loop (fun b => g b c d) (36-3*d-2*c+1)) ((36-3*d)/2+1) else 0
def capacity := clipped (rowCols 82 131071 (66*178411)) (extraCol 131071 (66*178411))
def demand := clipped (baseFee 66) (extraFee 66)

theorem sum0 : subtotal capacity 0 = 123649423219 ∧ subtotal demand 0 = 419404 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 106589201360 ∧ subtotal demand 1 = 374946 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 90519059545 ∧ subtotal demand 2 = 330847 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 75476880780 ∧ subtotal demand 3 = 287054 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 61502645207 ∧ subtotal demand 4 = 243644 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 48638430104 ∧ subtotal demand 5 = 200828 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 37303888575 ∧ subtotal demand 6 = 160726 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 27193838172 ∧ subtotal demand 7 = 122298 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 18738676334 ∧ subtotal demand 8 = 88071 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 11617173475 ∧ subtotal demand 9 = 57103 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 6274123580 ∧ subtotal demand 10 = 32376 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 0 ∧ subtotal demand 11 = 0 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 0 ∧ subtotal demand 12 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (123649423219,419404),
  (106589201360,374946),
  (90519059545,330847),
  (75476880780,287054),
  (61502645207,243644),
  (48638430104,200828),
  (37303888575,160726),
  (27193838172,122298),
  (18738676334,88071),
  (11617173475,57103),
  (6274123580,32376),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<13) :
    subtotal capacity i = cols i ∧ subtotal demand i = fees i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<13 → subtotal g i = data i) :
    rows 36 10 g = loop data 13 := by
  unfold rows
  rw [show 36/3+1=13 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+37835583) :
    a = 262144*b+37835583 := by rw [ha,hb,he]

theorem surplus :
    heightSum 131071 (66*178411) = 262144 * bill 66 + 37835583 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 131071 by decide) (66*178411)).symm.trans hc
  have hb := (fee_rows 66).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 66 89 36 10 131071 (66*178411),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Scalar7106.Contact.JointSeed
end
