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
def capacity := clipped (rowCols 181 132005 (145*178421)) (extraCol 132005 (145*178421))
def demand := clipped (baseFee 145) (extraFee 145)

theorem sum0 : subtotal capacity 0 = 2888149391680 ∧ subtotal demand 0 = 9684167 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2710591957035 ∧ subtotal demand 1 = 9234666 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2537452664565 ∧ subtotal demand 2 = 8788120 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2368806745510 ∧ subtotal demand 3 = 8344030 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2204731543190 ∧ subtotal demand 4 = 7902027 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 2045306513005 ∧ subtotal demand 5 = 7461876 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 1890613222435 ∧ subtotal demand 6 = 7023472 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1740735351040 ∧ subtotal demand 7 = 6586844 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 1595758690460 ∧ subtotal demand 8 = 6152151 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1455771144415 ∧ subtotal demand 9 = 5719686 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1320862728705 ∧ subtotal demand 10 = 5289872 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1191125571210 ∧ subtotal demand 11 = 4863266 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1066653911890 ∧ subtotal demand 12 = 4440555 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 947544102785 ∧ subtotal demand 13 = 4022560 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 835615773685 ∧ subtotal demand 14 = 3618360 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 729311218300 ∧ subtotal demand 15 = 3221528 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 630489638895 ∧ subtotal demand 16 = 2841771 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 537534934170 ∧ subtotal demand 17 = 2472459 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 452318344000 ∧ subtotal demand 18 = 2123859 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 373206740375 ∧ subtotal demand 19 = 1789303 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 302097366220 ∧ subtotal demand 20 = 1479693 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 237339934810 ∧ subtotal demand 21 = 1188312 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 180857824125 ∧ subtotal demand 22 = 926722 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 130983456720 ∧ subtotal demand 23 = 688140 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal demand 24 = 0 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal demand 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal demand 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal demand 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (2888149391680,9684167),
  (2710591957035,9234666),
  (2537452664565,8788120),
  (2368806745510,8344030),
  (2204731543190,7902027),
  (2045306513005,7461876),
  (1890613222435,7023472),
  (1740735351040,6586844),
  (1595758690460,6152151),
  (1455771144415,5719686),
  (1320862728705,5289872),
  (1191125571210,4863266),
  (1066653911890,4440555),
  (947544102785,4022560),
  (835615773685,3618360),
  (729311218300,3221528),
  (630489638895,2841771),
  (537534934170,2472459),
  (452318344000,2123859),
  (373206740375,1789303),
  (302097366220,1479693),
  (237339934810,1188312),
  (180857824125,926722),
  (130983456720,688140),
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

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+953416009) :
    a = 262144*b+953416009 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132005 (145*178421) = 262144 * bill 145 + 953416009 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132005 by decide) (145*178421)).symm.trans hc
  have hb := (fee_rows 145).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 145 195 84 23 132005 (145*178421),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
