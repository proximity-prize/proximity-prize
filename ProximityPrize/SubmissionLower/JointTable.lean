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
    loop (fun c => loop (fun b => g b c d) (85-3*d-2*c+1)) ((85-3*d)/2+1) else 0
def capacity := clipped (rowCols 173 132001 (147*178402)) (extraCol 132001 (147*178402))
def demand := clipped (baseFee 147) (extraFee 147)

theorem sum0 : subtotal capacity 0 = 3047575025369 ∧ subtotal demand 0 = 10220197 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2862683753922 ∧ subtotal demand 1 = 9753572 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2682217168393 ∧ subtotal demand 2 = 9289248 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2506251570732 ∧ subtotal demand 3 = 8826735 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2334865374905 ∧ subtotal demand 4 = 8365675 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 2168139106894 ∧ subtotal demand 5 = 7905842 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 2006155404697 ∧ subtotal demand 6 = 7447142 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1848999018328 ∧ subtotal demand 7 = 6989613 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 1696779169149 ∧ subtotal demand 8 = 6533509 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1549651909202 ∧ subtotal demand 9 = 6079376 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1407708324549 ∧ subtotal demand 10 = 5627632 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1271041613268 ∧ subtotal demand 11 = 5178827 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1139780761824 ∧ subtotal demand 12 = 4733767 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1015791717035 ∧ subtotal demand 13 = 4301473 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 897438318835 ∧ subtotal demand 14 = 3875163 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 786620669940 ∧ subtotal demand 15 = 3464476 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 681691966680 ∧ subtotal demand 16 = 3062630 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 584558984601 ∧ subtotal demand 17 = 2679792 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 493556491056 ∧ subtotal demand 18 = 2309138 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 410619251175 ∧ subtotal demand 19 = 1961459 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 334059357814 ∧ subtotal demand 20 = 1629857 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 265836168708 ∧ subtotal demand 21 = 1325769 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 204244263685 ∧ subtotal demand 22 = 1042237 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 151269489576 ∧ subtotal demand 23 = 791370 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal demand 24 = 0 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal demand 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal demand 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal demand 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (3047575025369,10220197),
  (2862683753922,9753572),
  (2682217168393,9289248),
  (2506251570732,8826735),
  (2334865374905,8365675),
  (2168139106894,7905842),
  (2006155404697,7447142),
  (1848999018328,6989613),
  (1696779169149,6533509),
  (1549651909202,6079376),
  (1407708324549,5627632),
  (1271041613268,5178827),
  (1139780761824,4733767),
  (1015791717035,4301473),
  (897438318835,3875163),
  (786620669940,3464476),
  (681691966680,3062630),
  (584558984601,2679792),
  (493556491056,2309138),
  (410619251175,1961459),
  (334059357814,1629857),
  (265836168708,1325769),
  (204244263685,1042237),
  (151269489576,791370),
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
    rows 85 23 g = loop data 29 := by
  unfold rows
  rw [show 85/3+1=29 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+407334481) :
    a = 262144*b+407334481 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132001 (147*178402) = 262144 * bill 147 + 407334481 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132001 by decide) (147*178402)).symm.trans hc
  have hb := (fee_rows 147).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 147 198 85 23 132001 (147*178402),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
