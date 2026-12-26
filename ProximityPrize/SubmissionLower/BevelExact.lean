-- EntryTable
import ProximityPrize.SubmissionLower.BevelDrop
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.Entry
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 26 then
    loop (fun c => loop (fun b => g b c d) (93-3*d-2*c+1)) ((93-3*d)/2+1) else 0
def capacity := clipped (rowArea 132042 (161*178382))
def demand := clipped (rowBill 161)

theorem sum0 : subtotal capacity 0 = 4367158384448 ∧ subtotal demand 0 = 14636417 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 4124201812248 ∧ subtotal demand 1 = 14023922 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 3886392057940 ∧ subtotal demand 2 = 13413475 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 3653849416924 ∧ subtotal demand 3 = 12804678 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 3426694184600 ∧ subtotal demand 4 = 12197253 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 3205046656368 ∧ subtotal demand 5 = 11591042 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 2989027127628 ∧ subtotal demand 6 = 10986007 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 2778755893780 ∧ subtotal demand 7 = 10382230 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 2574353250224 ∧ subtotal demand 8 = 9779913 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 2375939492360 ∧ subtotal demand 9 = 9179378 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2183634915588 ∧ subtotal demand 10 = 8581067 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1997559815308 ∧ subtotal demand 11 = 7985542 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1817834486920 ∧ subtotal demand 12 = 7393485 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1646671100514 ∧ subtotal demand 13 = 6815284 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 1482121646664 ∧ subtotal demand 14 = 6242766 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 1326421997366 ∧ subtotal demand 15 = 5686905 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1177600837414 ∧ subtotal demand 16 = 5139472 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 1037917872752 ∧ subtotal demand 17 = 4612045 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 905378350352 ∧ subtotal demand 18 = 4096321 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 782265942148 ∧ subtotal demand 19 = 3604500 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 666562390902 ∧ subtotal demand 20 = 3128187 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 560576586368 ∧ subtotal demand 21 = 2680227 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 462269669820 ∧ subtotal demand 22 = 2252135 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 373978920042 ∧ subtotal demand 23 = 1857445 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 293645869704 ∧ subtotal demand 24 = 1487576 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 223636385050 ∧ subtotal demand 25 = 1156770 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 161872258104 ∧ subtotal demand 26 = 856332 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal demand 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal demand 29 = 0 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal demand 30 = 0 := by decide +kernel

theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (4367158384448,14636417),
  (4124201812248,14023922),
  (3886392057940,13413475),
  (3653849416924,12804678),
  (3426694184600,12197253),
  (3205046656368,11591042),
  (2989027127628,10986007),
  (2778755893780,10382230),
  (2574353250224,9779913),
  (2375939492360,9179378),
  (2183634915588,8581067),
  (1997559815308,7985542),
  (1817834486920,7393485),
  (1646671100514,6815284),
  (1482121646664,6242766),
  (1326421997366,5686905),
  (1177600837414,5139472),
  (1037917872752,4612045),
  (905378350352,4096321),
  (782265942148,3604500),
  (666562390902,3128187),
  (560576586368,2680227),
  (462269669820,2252135),
  (373978920042,1857445),
  (293645869704,1487576),
  (223636385050,1156770),
  (161872258104,856332),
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
    rows 93 26 g = loop data 32 := by
  unfold rows
  rw [show 93/3+1=32 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+199199680) :
    a = 262144*b+199199680 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132042 (161*178382) = 262144 * bill 161 + 199199680 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132042 by decide) (161*178382)).symm.trans hc
  have hb := (fee_rows 161).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 161 217 93 26 132042 (161*178382),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed.Entry
end
