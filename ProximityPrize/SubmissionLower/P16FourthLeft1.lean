import ProximityPrize.SubmissionLower.P16JointBridge

set_option linter.all false
set_option Elab.async false

section UnitFourthLeft1
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 4559144219730 ∧ subtotal (demand 165) 1 = 15544907 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 3347403629400 ∧ subtotal (demand 165) 6 = 12321062 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2484852692328 ∧ subtotal (demand 165) 10 = 9775124 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1901111358825 ∧ subtotal (demand 165) 13 = 7878078 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1369963557396 ∧ subtotal (demand 165) 16 = 5986551 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 387294436620 ∧ subtotal (demand 165) 23 = 1924298 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 165) 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 165) 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal (demand 165) 29 = 0 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal (demand 165) 30 = 0 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal (demand 165) 31 = 0 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal (demand 165) 32 = 0 := by decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft1

section UnitFourthLeft2
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 4305586336200 ∧ subtotal (demand 165) 2 = 14896328 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 3578293913418 ∧ subtotal (demand 165) 5 = 12962369 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 2691090828162 ∧ subtotal (demand 165) 9 = 10408103 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 1717099979634 ∧ subtotal (demand 165) 14 = 7241533 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 1207086054525 ∧ subtotal (demand 165) 17 = 5370458 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 504557470890 ∧ subtotal (demand 165) 22 = 2460490 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 84293833302 ∧ subtotal (demand 165) 26 = 443318 := by decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft2

section UnitFourthLeft3
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 4057509301110 ∧ subtotal (demand 165) 3 = 14249888 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 3815037148752 ∧ subtotal (demand 165) 4 = 13605293 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 2903678052480 ∧ subtotal (demand 165) 8 = 11043683 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 1540009455795 ∧ subtotal (demand 165) 15 = 6610651 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 903331315719 ∧ subtotal (demand 165) 19 = 4167723 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 762701619960 ∧ subtotal (demand 165) 20 = 3584063 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 278075168820 ∧ subtotal (demand 165) 24 = 1407879 := by decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft3

section UnitFourthLeftSum
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<33 → subtotal g i = data i) :
    rows 96 26 g = loop data 33 := by
  unfold rows
  rw [show 96/3+1=33 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([4818058917408,4559144219730,4305586336200,4057509301110,3815037148752,3578293913418,3347403629400,3122490330990,2903678052480,2691090828162,2484852692328,2285087679270,2091919823280,1901111358825,1717099979634,1540009455795,1369963557396,1207086054525,1051500717270,903331315719,762701619960,629735438502,504557470890,387294436620,278075168820,177030614250,84293833302,0,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([16196039,15544907,14896328,14249888,13605293,12962369,12321062,11681438,11043683,10408103,9775124,9145292,8519273,7878078,7241533,6610651,5986551,5370458,4763703,4167723,3584063,3014388,2460490,1924298,1407879,913438,443318,0,0,0,0,0,0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<33) :
    subtotal capacity i = value0 i ∧ subtotal (demand 165) i = value1 i := by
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
theorem calc0 : heightSum 132102 (165*178305-0) = 56573943894036 := by
  rw [← col_rows (show 0<132102 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 165 = 216115370 := by
  rw [← fee_rows 165]
  refine Eq.trans (table (demand 165) value1 (fun i hi => (values i hi).2)) ?_
  decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeftSum
