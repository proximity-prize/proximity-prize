import ProximityPrize.SubmissionLower.JointRows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 23 then
    loop (fun c => loop (fun b => g b c d) (84-3*d-2*c+1)) ((84-3*d)/2+1) else 0
def capacity := clipped (rowCols 173 132006 (146*178411)) (extraCol 132006 (146*178411))
def demand := clipped (baseFee 146) (extraFee 146)

theorem sum0 : subtotal capacity 0 = 2935443597096 ∧ subtotal demand 0 = 9845614 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2755365184634 ∧ subtotal demand 1 = 9390639 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2579699512606 ∧ subtotal demand 2 = 8938095 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2408522873412 ∧ subtotal demand 3 = 8487522 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2241913671548 ∧ subtotal demand 4 = 8038592 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 2079952423606 ∧ subtotal demand 5 = 7591109 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 1922721758274 ∧ subtotal demand 6 = 7145009 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1770306416336 ∧ subtotal demand 7 = 6700360 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 1622812031280 ∧ subtotal demand 8 = 6257433 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1480383909906 ∧ subtotal demand 9 = 5816765 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1343113129286 ∧ subtotal demand 10 = 5378807 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1211092878588 ∧ subtotal demand 11 = 4944140 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1084451307366 ∧ subtotal demand 12 = 4513598 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 963296778410 ∧ subtotal demand 13 = 4088058 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 849478672706 ∧ subtotal demand 14 = 3676739 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 741388923720 ∧ subtotal demand 15 = 3273018 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 640909025652 ∧ subtotal demand 16 = 2886729 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 546395248728 ∧ subtotal demand 17 = 2511147 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 459753540480 ∧ subtotal demand 18 = 2156712 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 379324501710 ∧ subtotal demand 19 = 1816655 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 307035657422 ∧ subtotal demand 20 = 1502035 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 241208738628 ∧ subtotal demand 21 = 1206026 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 183797582350 ∧ subtotal demand 22 = 940350 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 133106451984 ∧ subtotal demand 23 = 698112 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal demand 24 = 0 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal demand 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal demand 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal demand 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (2935443597096,9845614),
  (2755365184634,9390639),
  (2579699512606,8938095),
  (2408522873412,8487522),
  (2241913671548,8038592),
  (2079952423606,7591109),
  (1922721758274,7145009),
  (1770306416336,6700360),
  (1622812031280,6257433),
  (1480383909906,5816765),
  (1343113129286,5378807),
  (1211092878588,4944140),
  (1084451307366,4513598),
  (963296778410,4088058),
  (849478672706,3676739),
  (741388923720,3273018),
  (640909025652,2886729),
  (546395248728,2511147),
  (459753540480,2156712),
  (379324501710,1816655),
  (307035657422,1502035),
  (241208738628,1206026),
  (183797582350,940350),
  (133106451984,698112),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<29) :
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
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<29 → subtotal g i = data i) :
    rows 84 23 g = loop data 29 := by
  unfold rows
  rw [show 84/3+1=29 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+54977712) :
    a = 262144*b+54977712 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132006 (146*178411) = 262144 * bill 146 + 54977712 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132006 by decide) (146*178411)).symm.trans hc
  have hb := (fee_rows 146).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 146 197 84 23 132006 (146*178411),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
