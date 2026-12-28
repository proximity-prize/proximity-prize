-- Direct-primitive pure-Nat fused kernel evaluators over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all definitions and theorems preserved.
-- EntryTable
import ProximityPrize.SubmissionLower.BevelDrop
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.Entry
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 27 then
    loop (fun c => loop (fun b => g b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1) else 0
def capacity := clipped (rowArea 132040 (170*178353))
def demand := clipped (rowBill 170)

private theorem sum_of_fast (d cap dem : ℕ)
    (h : (Nat.beq (subEntryFast (rowArea 132040 30320010) d) cap &&
          Nat.beq (subEntryFast (rowBill 170) d) dem) = true) :
    subtotal capacity d = cap ∧ subtotal demand d = dem := by
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  have h1 := subEntryFast_eq (rowArea 132040 30320010) d
  have h2 := subEntryFast_eq (rowBill 170) d
  exact ⟨by unfold subtotal capacity; change _ = cap; rw [← h1, h.1],
         by unfold subtotal demand; rw [← h2, h.2]⟩

theorem sum0 : subtotal capacity 0 = 5391319825800 ∧ subtotal demand 0 = 18068966 :=
  sum_of_fast 0 5391319825800 18068966 (by decide +kernel)
theorem sum1 : subtotal capacity 1 = 5106317538400 ∧ subtotal demand 1 = 17350911 :=
  sum_of_fast 1 5106317538400 17350911 (by decide +kernel)
theorem sum2 : subtotal capacity 2 = 4827059957300 ∧ subtotal demand 2 = 16635193 :=
  sum_of_fast 2 4827059957300 16635193 (by decide +kernel)
theorem sum3 : subtotal capacity 3 = 4553674340600 ∧ subtotal demand 3 = 15921396 :=
  sum_of_fast 3 4553674340600 15921396 (by decide +kernel)
theorem sum4 : subtotal capacity 4 = 4286287946400 ∧ subtotal demand 4 = 15209224 :=
  sum_of_fast 4 4286287946400 15209224 (by decide +kernel)
theorem sum5 : subtotal capacity 5 = 4025028032800 ∧ subtotal demand 5 = 14498501 :=
  sum_of_fast 5 4025028032800 14498501 (by decide +kernel)
theorem sum6 : subtotal capacity 6 = 3770021857900 ∧ subtotal demand 6 = 13789171 :=
  sum_of_fast 6 3770021857900 13789171 (by decide +kernel)
theorem sum7 : subtotal capacity 7 = 3521396679800 ∧ subtotal demand 7 = 13081298 :=
  sum_of_fast 7 3521396679800 13081298 (by decide +kernel)
theorem sum8 : subtotal capacity 8 = 3279279756600 ∧ subtotal demand 8 = 12375066 :=
  sum_of_fast 8 3279279756600 12375066 (by decide +kernel)
theorem sum9 : subtotal capacity 9 = 3043798346400 ∧ subtotal demand 9 = 11670779 :=
  sum_of_fast 9 3043798346400 11670779 (by decide +kernel)
theorem sum10 : subtotal capacity 10 = 2815079707300 ∧ subtotal demand 10 = 10968861 :=
  sum_of_fast 10 2815079707300 10968861 (by decide +kernel)
theorem sum11 : subtotal capacity 11 = 2593251097400 ∧ subtotal demand 11 = 10269856 :=
  sum_of_fast 11 2593251097400 10269856 (by decide +kernel)
theorem sum12 : subtotal capacity 12 = 2378439774800 ∧ subtotal demand 12 = 9574428 :=
  sum_of_fast 12 2378439774800 9574428 (by decide +kernel)
theorem sum13 : subtotal capacity 13 = 2170772997600 ∧ subtotal demand 13 = 8883361 :=
  sum_of_fast 13 2170772997600 8883361 (by decide +kernel)
theorem sum14 : subtotal capacity 14 = 1972714598820 ∧ subtotal demand 14 = 8208290 :=
  sum_of_fast 14 1972714598820 8208290 (by decide +kernel)
theorem sum15 : subtotal capacity 15 = 1782080168010 ∧ subtotal demand 15 = 7540029 :=
  sum_of_fast 15 1782080168010 7540029 (by decide +kernel)
theorem sum16 : subtotal capacity 16 = 1601358576600 ∧ subtotal demand 16 = 6890820 :=
  sum_of_fast 16 1601358576600 6890820 (by decide +kernel)
theorem sum17 : subtotal capacity 17 = 1428340771850 ∧ subtotal demand 17 = 6251400 :=
  sum_of_fast 17 1428340771850 6251400 (by decide +kernel)
theorem sum18 : subtotal capacity 18 = 1265540795640 ∧ subtotal demand 18 = 5634636 :=
  sum_of_fast 18 1265540795640 5634636 (by decide +kernel)
theorem sum19 : subtotal capacity 19 = 1110724820900 ∧ subtotal demand 19 = 5031170 :=
  sum_of_fast 19 1110724820900 5031170 (by decide +kernel)
theorem sum20 : subtotal capacity 20 = 966432192000 ∧ subtotal demand 20 = 4454512 :=
  sum_of_fast 20 966432192000 4454512 (by decide +kernel)
theorem sum21 : subtotal capacity 21 = 830404224690 ∧ subtotal demand 21 = 3895191 :=
  sum_of_fast 21 830404224690 3895191 (by decide +kernel)
theorem sum22 : subtotal capacity 22 = 705206702400 ∧ subtotal demand 22 = 3367383 :=
  sum_of_fast 22 705206702400 3367383 (by decide +kernel)
theorem sum23 : subtotal capacity 23 = 588558887600 ∧ subtotal demand 23 = 2861506 :=
  sum_of_fast 23 588558887600 2861506 (by decide +kernel)
theorem sum24 : subtotal capacity 24 = 483056272720 ∧ subtotal demand 24 = 2392446 :=
  sum_of_fast 24 483056272720 2392446 (by decide +kernel)
theorem sum25 : subtotal capacity 25 = 386397175060 ∧ subtotal demand 25 = 1950504 :=
  sum_of_fast 25 386397175060 1950504 (by decide +kernel)
theorem sum26 : subtotal capacity 26 = 301207010940 ∧ subtotal demand 26 = 1551295 :=
  sum_of_fast 26 301207010940 1551295 (by decide +kernel)
theorem sum27 : subtotal capacity 27 = 225163020450 ∧ subtotal demand 27 = 1184985 :=
  sum_of_fast 27 225163020450 1184985 (by decide +kernel)
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal demand 28 = 0 :=
  sum_of_fast 28 0 0 (by decide +kernel)
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal demand 29 = 0 :=
  sum_of_fast 29 0 0 (by decide +kernel)
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal demand 30 = 0 :=
  sum_of_fast 30 0 0 (by decide +kernel)

theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal demand 32 = 0 :=
  sum_of_fast 32 0 0 (by decide +kernel)
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal demand 31 = 0 :=
  sum_of_fast 31 0 0 (by decide +kernel)

def subtotals : List (ℕ × ℕ) := [
  (5391319825800,18068966),
  (5106317538400,17350911),
  (4827059957300,16635193),
  (4553674340600,15921396),
  (4286287946400,15209224),
  (4025028032800,14498501),
  (3770021857900,13789171),
  (3521396679800,13081298),
  (3279279756600,12375066),
  (3043798346400,11670779),
  (2815079707300,10968861),
  (2593251097400,10269856),
  (2378439774800,9574428),
  (2170772997600,8883361),
  (1972714598820,8208290),
  (1782080168010,7540029),
  (1601358576600,6890820),
  (1428340771850,6251400),
  (1265540795640,5634636),
  (1110724820900,5031170),
  (966432192000,4454512),
  (830404224690,3895191),
  (705206702400,3367383),
  (588558887600,2861506),
  (483056272720,2392446),
  (386397175060,1950504),
  (301207010940,1551295),
  (225163020450,1184985),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<33) :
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

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<33 → subtotal g i = data i) :
    rows 98 27 g = loop data 33 := by
  unfold rows
  rw [show 98/3+1=33 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+1054831148) :
    a = 262144*b+1054831148 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132040 (170*178353) = 262144 * bill 170 + 1054831148 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132040 by decide) (170*178353)).symm.trans hc
  have hb := (fee_rows 170).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 170 229 98 27 132040 (170*178353),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed.Entry
end
