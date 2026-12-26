import ProximityPrize.SubmissionLower.ScalarJointRows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
open Aster71
namespace Scalar7108.Contact.JointSeed
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 10 then
    loop (fun c => loop (fun b => g b c d) (36-3*d-2*c+1)) ((36-3*d)/2+1) else 0
def capacity := clipped (rowCols 83 131071 (68*178392)) (extraCol 131071 (68*178392))
def demand := clipped (baseFee 68) (extraFee 68)

theorem sum0 : subtotal capacity 0 = 133023372215 ∧ subtotal demand 0 = 452259 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 114634795079 ∧ subtotal demand 1 = 404057 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 97316321869 ∧ subtotal demand 2 = 356198 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 81107968771 ∧ subtotal demand 3 = 308674 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 66055545449 ∧ subtotal demand 4 = 261623 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 52214351387 ∧ subtotal demand 5 = 215339 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 40031322075 ∧ subtotal demand 6 = 172092 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 29170389372 ∧ subtotal demand 7 = 130748 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 20092539719 ∧ subtotal demand 8 = 94006 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 12451402375 ∧ subtotal demand 9 = 60851 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 6721889900 ∧ subtotal demand 10 = 34440 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 0 ∧ subtotal demand 11 = 0 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 0 ∧ subtotal demand 12 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (133023372215,452259),
  (114634795079,404057),
  (97316321869,356198),
  (81107968771,308674),
  (66055545449,261623),
  (52214351387,215339),
  (40031322075,172092),
  (29170389372,130748),
  (20092539719,94006),
  (12451402375,60851),
  (6721889900,34440),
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

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+6102883) :
    a = 262144*b+6102883 := by rw [ha,hb,he]

theorem surplus :
    heightSum 131071 (68*178392) = 262144 * bill 68 + 6102883 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 131071 by decide) (68*178392)).symm.trans hc
  have hb := (fee_rows 68).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 68 92 36 10 131071 (68*178392),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Scalar7108.Contact.JointSeed
end
