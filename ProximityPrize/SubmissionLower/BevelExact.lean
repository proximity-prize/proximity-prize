-- EntryTable
import ProximityPrize.SubmissionLower.BevelDrop
set_option linter.all false
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.Entry
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 25 then
    loop (fun c => loop (fun b => g b c d) (93-3*d-2*c+1)) ((93-3*d)/2+1) else 0
def capacity := clipped (rowArea 132034 (163*178373))
def demand := clipped (rowBill 163)

theorem sum0 : subtotal capacity 0 = 4479995488417 ∧ subtotal demand 0 = 15032445 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 4231011490340 ∧ subtotal demand 1 = 14404006 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 3987392406507 ∧ subtotal demand 2 = 13777838 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 3749261021520 ∧ subtotal demand 3 = 13153601 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 3516740120025 ∧ subtotal demand 4 = 12531075 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 3289952486712 ∧ subtotal demand 5 = 11910160 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 3069020906315 ∧ subtotal demand 6 = 11290876 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 2854068163612 ∧ subtotal demand 7 = 10673363 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 2645217043425 ∧ subtotal demand 8 = 10057881 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 2442590330620 ∧ subtotal demand 9 = 9444810 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2246310810107 ∧ subtotal demand 10 = 8834650 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 2056501266840 ∧ subtotal demand 11 = 8228021 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1873284485817 ∧ subtotal demand 12 = 7625663 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1696783252080 ∧ subtotal demand 13 = 7028436 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 1527120350715 ∧ subtotal demand 14 = 6437320 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 1366598305140 ∧ subtotal demand 15 = 5863610 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1213184220300 ∧ subtotal demand 16 = 5298848 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 1069204809432 ∧ subtotal demand 17 = 4754939 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 932603383946 ∧ subtotal demand 18 = 4223345 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 805730978932 ∧ subtotal demand 19 = 3716599 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 686506980231 ∧ subtotal demand 20 = 3226065 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 577307900080 ∧ subtotal demand 21 = 2764929 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 476032015445 ∧ subtotal demand 22 = 2324461 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 385084462464 ∧ subtotal demand 23 = 1918542 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 302343553490 ∧ subtotal demand 24 = 1538340 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 230243367640 ∧ subtotal demand 25 = 1198450 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal demand 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal demand 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal demand 29 = 0 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal demand 30 = 0 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (4479995488417,15032445),
  (4231011490340,14404006),
  (3987392406507,13777838),
  (3749261021520,13153601),
  (3516740120025,12531075),
  (3289952486712,11910160),
  (3069020906315,11290876),
  (2854068163612,10673363),
  (2645217043425,10057881),
  (2442590330620,9444810),
  (2246310810107,8834650),
  (2056501266840,8228021),
  (1873284485817,7625663),
  (1696783252080,7028436),
  (1527120350715,6437320),
  (1366598305140,5863610),
  (1213184220300,5298848),
  (1069204809432,4754939),
  (932603383946,4223345),
  (805730978932,3716599),
  (686506980231,3226065),
  (577307900080,2764929),
  (476032015445,2324461),
  (385084462464,1918542),
  (302343553490,1538340),
  (230243367640,1198450),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<32) :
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
  · exact sum29
  · exact sum30
  · exact sum31

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<32 → subtotal g i = data i) :
    rows 93 25 g = loop data 32 := by
  unfold rows
  rw [show 93/3+1=32 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+16882840) :
    a = 262144*b+16882840 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132034 (163*178373) = 262144 * bill 163 + 16882840 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132034 by decide) (163*178373)).symm.trans hc
  have hb := (fee_rows 163).symm.trans hf
  exact join ha hb (by decide +kernel)

end Aster71.Contact.JointSeed.Entry
end
