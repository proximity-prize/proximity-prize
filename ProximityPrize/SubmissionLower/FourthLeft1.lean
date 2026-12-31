import ProximityPrize.SubmissionLower.JointBridge

set_option linter.all false
set_option Elab.async false

section UnitFourthLeft1
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 4559670284310 ∧ subtotal (demand 165) 1 = 15507947 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 3347789541150 ∧ subtotal (demand 165) 6 = 12280392 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 2485138492506 ∧ subtotal (demand 165) 10 = 9731486 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1905691668550 ∧ subtotal (demand 165) 13 = 7851989 := by decide +kernel
theorem sum16 : subtotal capacity 16 = 1390076410013 ∧ subtotal (demand 165) 16 = 6033235 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 484075456235 ∧ subtotal (demand 165) 23 = 2387079 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 165) 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 165) 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal (demand 165) 29 = 0 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal (demand 165) 30 = 0 := by decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal (demand 165) 31 = 0 := by decide +kernel
theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal (demand 165) 32 = 0 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft1

section UnitFourthLeft2
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 4306083135650 ∧ subtotal (demand 165) 2 = 14858626 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 3578706583686 ∧ subtotal (demand 165) 5 = 12922441 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 2691400580374 ∧ subtotal (demand 165) 9 = 10365207 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 1726069383894 ∧ subtotal (demand 165) 14 = 7235332 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 1233978096775 ∧ subtotal (demand 165) 17 = 5450732 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 587086211072 ∧ subtotal (demand 165) 22 = 2840251 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 234105272600 ∧ subtotal (demand 165) 26 = 1229550 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft2

section UnitFourthLeft3
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 4057977433970 ∧ subtotal (demand 165) 3 = 14211444 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 3815477232304 ∧ subtotal (demand 165) 4 = 13566107 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 2904012486460 ∧ subtotal (demand 165) 8 = 11001529 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 1553417182626 ∧ subtotal (demand 165) 15 = 6625206 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 948513115303 ∧ subtotal (demand 165) 19 = 4342077 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 819443753495 ∧ subtotal (demand 165) 20 = 3820026 := by decide +kernel
theorem sum24 : subtotal capacity 24 = 391575364141 ∧ subtotal (demand 165) 24 = 1969623 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft3

section UnitFourthLeftSum
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<33 → subtotal g i = data i) :
    rows 96 26 g = loop data 33 := by
  unfold rows
  rw [show 96/3+1=33 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([4818614826916,4559670284310,4306083135650,4057977433970,3815477232304,3578706583686,3347789541150,3122850157730,2904012486460,2691400580374,2485138492506,2285350275890,2092159983560,1905691668550,1726069383894,1553417182626,1390076410013,1233978096775,1087487990202,948513115303,819443753495,698162829189,587086211072,484075456235,391575364141,307427317186,234105272600,0,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([16159821,15507947,14858626,14211444,13566107,12922441,12280392,11640026,11001529,10365207,9731486,9100912,8474151,7851989,7235332,6625206,6033235,5450732,4889937,4342077,3820026,3314907,2840251,2387079,1969623,1578796,1229550,0,0,0,0,0,0] : List ℕ)[i]?.getD 0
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
theorem calc0 : heightSum 132104 (165*178315-0) = 57432341065787 := by
  rw [← col_rows (show 0<132104 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 165 = 219388829 := by
  rw [← fee_rows 165]
  refine Eq.trans (table (demand 165) value1 (fun i hi => (values i hi).2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeftSum
