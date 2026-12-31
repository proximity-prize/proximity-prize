import ProximityPrize.SubmissionLower.P16JointBridge
import ProximityPrize.SubmissionLower.P16JointValuesB
import ProximityPrize.SubmissionLower.P16JointValuesC

set_option linter.all false
set_option Elab.async false

section UnitJointValuesD
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum41 : subtotal capacity 41 = 0 ∧ subtotal demand 41 = 0 := by decide +kernel
theorem sum42 : subtotal capacity 42 = 0 ∧ subtotal demand 42 = 0 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 13154860524905 ∧ subtotal demand 3 = 45557661 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 12575017158550 ∧ subtotal demand 4 = 44045935 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 10355248128980 ∧ subtotal demand 8 = 38024091 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 6879345582395 ∧ subtotal demand 15 = 27594357 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 5129251002695 ∧ subtotal demand 19 = 21686757 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 4721869949120 ∧ subtotal demand 20 = 20233147 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 3217824378320 ∧ subtotal demand 24 = 14557257 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 1094068741275 ∧ subtotal demand 31 = 5457215 := by decide +kernel

end Pine71.Contact.JointSeed
end
end UnitJointValuesD

section UnitJointTable
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (14951533422920,50113827),
  (14343282398500,48591025),
  (13744336852025,47072517),
  (13154860524905,45557661),
  (12575017158550,44045935),
  (12004970494370,42536937),
  (11444884273775,41030385),
  (10894922238175,39526117),
  (10355248128980,38024091),
  (9826025687600,36524385),
  (9307418655445,35027197),
  (8799590773925,33532845),
  (8302705784450,32041767),
  (7816927428430,30554521),
  (7342419447275,29071785),
  (6879345582395,27594357),
  (6424063601200,26106085),
  (5980511438005,24624580),
  (5548852702080,23151037),
  (5129251002695,21686757),
  (4721869949120,20233147),
  (4326873150625,18791720),
  (3944424216480,17364095),
  (3574686755955,15951997),
  (3217824378320,14557257),
  (2874000692845,13181812),
  (2543379308800,11827705),
  (2226123835455,10497093),
  (1922398272800,9192256),
  (1632368332945,7915607),
  (1356201842240,6669697),
  (1094068741275,5457215),
  (846141084880,4280988),
  (612593042125,3143981),
  (393600896320,2049297),
  (189343045015,1000177),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<43) :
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
  · exact sum32
  · exact sum33
  · exact sum34
  · exact sum35
  · exact sum36
  · exact sum37
  · exact sum38
  · exact sum39
  · exact sum40
  · exact sum41
  · exact sum42

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<43 → subtotal g i = data i) :
    rows 128 35 g = loop data 43 := by
  unfold rows
  rw [show 128/3+1=43 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+1259119780) :
    a = 262144*b+1259119780 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132140 (219*178305) = 262144 * bill 219 + 1259119780 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132140 by decide) (219*178305)).symm.trans hc
  have hb := (fee_rows 219).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 219 295 128 35 132140 (219*178305),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Pine71.Contact.JointSeed
end
end UnitJointTable
