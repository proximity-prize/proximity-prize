import ProximityPrize.SubmissionLower.P16QuinticFast

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data2_0r0 : subtotal 2 (capacity 2) 0 = 629813630004 := by decide +kernel
private theorem data2_0r1 : subtotal 2 (capacity 2) 1 = 571649534790 := by decide +kernel
private theorem data2_0r2 : subtotal 2 (capacity 2) 2 = 515631568338 := by decide +kernel
private theorem data2_0r3 : subtotal 2 (capacity 2) 3 = 461836951482 ∧ subtotal 2 (capacity 2) 4 = 410342905056 ∧ subtotal 2 (capacity 2) 5 = 361226649894 := by decide +kernel
private theorem data2_0r6 : subtotal 2 (capacity 2) 6 = 314565406830 ∧ subtotal 2 (capacity 2) 7 = 270436396698 ∧ subtotal 2 (capacity 2) 8 = 228916840332 ∧ subtotal 2 (capacity 2) 9 = 190930087650 := by decide +kernel
private theorem data2_0r10 : subtotal 2 (capacity 2) 10 = 155722248084 ∧ subtotal 2 (capacity 2) 11 = 124231821336 ∧ subtotal 2 (capacity 2) 12 = 95690163360 ∧ subtotal 2 (capacity 2) 13 = 71051355630 ∧ subtotal 2 (capacity 2) 14 = 49533789312 := by decide +kernel
private theorem data2_0r15 : subtotal 2 (capacity 2) 15 = 32110694406 ∧ subtotal 2 (capacity 2) 16 = 0 ∧ subtotal 2 (capacity 2) 17 = 0 ∧ subtotal 2 (capacity 2) 18 = 0 := by decide +kernel
private def data2_0 (d : ℕ) := ([629813630004,571649534790,515631568338,461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_0 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (capacity 2) d = data2_0 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_0r0
  · exact data2_0r1
  · exact data2_0r2
  · exact data2_0r3.1
  · exact data2_0r3.2.1
  · exact data2_0r3.2.2
  · exact data2_0r6.1
  · exact data2_0r6.2.1
  · exact data2_0r6.2.2.1
  · exact data2_0r6.2.2.2
  · exact data2_0r10.1
  · exact data2_0r10.2.1
  · exact data2_0r10.2.2.1
  · exact data2_0r10.2.2.2.1
  · exact data2_0r10.2.2.2.2
  · exact data2_0r15.1
  · exact data2_0r15.2.1
  · exact data2_0r15.2.2.1
  · exact data2_0r15.2.2.2
private theorem calc2_0 : size 2 = 4483690043202 := by
  rw [← col_rows 2]
  refine Eq.trans (table 2 (capacity 2) data2_0 test2_0) ?_
  decide +kernel
private theorem data2_1r0 : subtotal 2 (demand 2 92) 0 = 1714955 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r1 : subtotal 2 (demand 2 92) 1 = 1594920 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r2 : subtotal 2 (demand 2 92) 2 = 1476050 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r3 : subtotal 2 (demand 2 92) 3 = 1358061 ∧ subtotal 2 (demand 2 92) 4 = 1240789 ∧ subtotal 2 (demand 2 92) 5 = 1124190 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r6 : subtotal 2 (demand 2 92) 6 = 1008340 ∧ subtotal 2 (demand 2 92) 7 = 893435 ∧ subtotal 2 (demand 2 92) 8 = 779791 ∧ subtotal 2 (demand 2 92) 9 = 671124 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r10 : subtotal 2 (demand 2 92) 10 = 565003 ∧ subtotal 2 (demand 2 92) 11 = 465606 ∧ subtotal 2 (demand 2 92) 12 = 370595 ∧ subtotal 2 (demand 2 92) 13 = 284654 ∧ subtotal 2 (demand 2 92) 14 = 205532 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r15 : subtotal 2 (demand 2 92) 15 = 138438 ∧ subtotal 2 (demand 2 92) 16 = 0 ∧ subtotal 2 (demand 2 92) 17 = 0 ∧ subtotal 2 (demand 2 92) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_1 (d : ℕ) := ([1714955,1594920,1476050,1358061,1240789,1124190,1008340,893435,779791,671124,565003,465606,370595,284654,205532,138438,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_1 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 92) d = data2_1 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_1r0
  · exact data2_1r1
  · exact data2_1r2
  · exact data2_1r3.1
  · exact data2_1r3.2.1
  · exact data2_1r3.2.2
  · exact data2_1r6.1
  · exact data2_1r6.2.1
  · exact data2_1r6.2.2.1
  · exact data2_1r6.2.2.2
  · exact data2_1r10.1
  · exact data2_1r10.2.1
  · exact data2_1r10.2.2.1
  · exact data2_1r10.2.2.2.1
  · exact data2_1r10.2.2.2.2
  · exact data2_1r15.1
  · exact data2_1r15.2.1
  · exact data2_1r15.2.2.1
  · exact data2_1r15.2.2.2
private theorem calc2_1 : bill 2 92 = 13891483 := by
  rw [← fee_rows 2 92]
  refine Eq.trans (table 2 (demand 2 92) data2_1 test2_1) ?_
  decide +kernel
private theorem data2_2r0 : subtotal 2 (demand 2 102) 0 = 2220250 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r1 : subtotal 2 (demand 2 102) 1 = 2064225 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r2 : subtotal 2 (demand 2 102) 2 = 1908745 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r3 : subtotal 2 (demand 2 102) 3 = 1753786 ∧ subtotal 2 (demand 2 102) 4 = 1599444 ∧ subtotal 2 (demand 2 102) 5 = 1445935 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r6 : subtotal 2 (demand 2 102) 6 = 1293595 ∧ subtotal 2 (demand 2 102) 7 = 1142880 ∧ subtotal 2 (demand 2 102) 8 = 994366 ∧ subtotal 2 (demand 2 102) 9 = 852874 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r10 : subtotal 2 (demand 2 102) 10 = 715428 ∧ subtotal 2 (demand 2 102) 11 = 587336 ∧ subtotal 2 (demand 2 102) 12 = 465665 ∧ subtotal 2 (demand 2 102) 13 = 356229 ∧ subtotal 2 (demand 2 102) 14 = 256132 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r15 : subtotal 2 (demand 2 102) 15 = 171738 ∧ subtotal 2 (demand 2 102) 16 = 0 ∧ subtotal 2 (demand 2 102) 17 = 0 ∧ subtotal 2 (demand 2 102) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_2 (d : ℕ) := ([2220250,2064225,1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_2 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 102) d = data2_2 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_2r0
  · exact data2_2r1
  · exact data2_2r2
  · exact data2_2r3.1
  · exact data2_2r3.2.1
  · exact data2_2r3.2.2
  · exact data2_2r6.1
  · exact data2_2r6.2.1
  · exact data2_2r6.2.2.1
  · exact data2_2r6.2.2.2
  · exact data2_2r10.1
  · exact data2_2r10.2.1
  · exact data2_2r10.2.2.1
  · exact data2_2r10.2.2.2.1
  · exact data2_2r10.2.2.2.2
  · exact data2_2r15.1
  · exact data2_2r15.2.1
  · exact data2_2r15.2.2.1
  · exact data2_2r15.2.2.2
private theorem calc2_2 : bill 2 102 = 17828628 := by
  rw [← fee_rows 2 102]
  refine Eq.trans (table 2 (demand 2 102) data2_2 test2_2) ?_
  decide +kernel
private theorem data2_3r0 : subtotal 2 (demand 2 98) 0 = 2009205 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r1 : subtotal 2 (demand 2 98) 1 = 1868415 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r2 : subtotal 2 (demand 2 98) 2 = 1728382 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r3 : subtotal 2 (demand 2 98) 3 = 1588978 ∧ subtotal 2 (demand 2 98) 4 = 1450195 ∧ subtotal 2 (demand 2 98) 5 = 1312145 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r6 : subtotal 2 (demand 2 98) 6 = 1175060 ∧ subtotal 2 (demand 2 98) 7 = 1039292 ∧ subtotal 2 (demand 2 98) 8 = 905313 ∧ subtotal 2 (demand 2 98) 9 = 777490 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r10 : subtotal 2 (demand 2 98) 10 = 653077 ∧ subtotal 2 (demand 2 98) 11 = 536916 ∧ subtotal 2 (demand 2 98) 12 = 426317 ∧ subtotal 2 (demand 2 98) 13 = 326627 ∧ subtotal 2 (demand 2 98) 14 = 235220 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r15 : subtotal 2 (demand 2 98) 15 = 157986 ∧ subtotal 2 (demand 2 98) 16 = 0 ∧ subtotal 2 (demand 2 98) 17 = 0 ∧ subtotal 2 (demand 2 98) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_3 (d : ℕ) := ([2009205,1868415,1728382,1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_3 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 98) d = data2_3 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_3r0
  · exact data2_3r1
  · exact data2_3r2
  · exact data2_3r3.1
  · exact data2_3r3.2.1
  · exact data2_3r3.2.2
  · exact data2_3r6.1
  · exact data2_3r6.2.1
  · exact data2_3r6.2.2.1
  · exact data2_3r6.2.2.2
  · exact data2_3r10.1
  · exact data2_3r10.2.1
  · exact data2_3r10.2.2.1
  · exact data2_3r10.2.2.2.1
  · exact data2_3r10.2.2.2.2
  · exact data2_3r15.1
  · exact data2_3r15.2.1
  · exact data2_3r15.2.2.1
  · exact data2_3r15.2.2.2
private theorem calc2_3 : bill 2 98 = 16190618 := by
  rw [← fee_rows 2 98]
  refine Eq.trans (table 2 (demand 2 98) data2_3 test2_3) ?_
  decide +kernel
private theorem data2_4r0 : subtotal 2 (demand 2 97) 0 = 1958320 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r1 : subtotal 2 (demand 2 97) 1 = 1821160 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r2 : subtotal 2 (demand 2 97) 2 = 1684818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r3 : subtotal 2 (demand 2 97) 3 = 1549140 ∧ subtotal 2 (demand 2 97) 4 = 1414092 ∧ subtotal 2 (demand 2 97) 5 = 1279760 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r6 : subtotal 2 (demand 2 97) 6 = 1146350 ∧ subtotal 2 (demand 2 97) 7 = 1014188 ∧ subtotal 2 (demand 2 97) 8 = 883720 ∧ subtotal 2 (demand 2 97) 9 = 759202 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r10 : subtotal 2 (demand 2 97) 10 = 637943 ∧ subtotal 2 (demand 2 97) 11 = 524671 ∧ subtotal 2 (demand 2 97) 12 = 416755 ∧ subtotal 2 (demand 2 97) 13 = 319429 ∧ subtotal 2 (demand 2 97) 14 = 230132 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r15 : subtotal 2 (demand 2 97) 15 = 154638 ∧ subtotal 2 (demand 2 97) 16 = 0 ∧ subtotal 2 (demand 2 97) 17 = 0 ∧ subtotal 2 (demand 2 97) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_4 (d : ℕ) := ([1958320,1821160,1684818,1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_4 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 97) d = data2_4 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_4r0
  · exact data2_4r1
  · exact data2_4r2
  · exact data2_4r3.1
  · exact data2_4r3.2.1
  · exact data2_4r3.2.2
  · exact data2_4r6.1
  · exact data2_4r6.2.1
  · exact data2_4r6.2.2.1
  · exact data2_4r6.2.2.2
  · exact data2_4r10.1
  · exact data2_4r10.2.1
  · exact data2_4r10.2.2.1
  · exact data2_4r10.2.2.2.1
  · exact data2_4r10.2.2.2.2
  · exact data2_4r15.1
  · exact data2_4r15.2.1
  · exact data2_4r15.2.2.1
  · exact data2_4r15.2.2.2
private theorem calc2_4 : bill 2 97 = 15794318 := by
  rw [← fee_rows 2 97]
  refine Eq.trans (table 2 (demand 2 97) data2_4 test2_4) ?_
  decide +kernel
private theorem data2_5r0 : subtotal 2 (demand 2 93) 0 = 1762140 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r1 : subtotal 2 (demand 2 93) 1 = 1638818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r2 : subtotal 2 (demand 2 93) 2 = 1516586 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r3 : subtotal 2 (demand 2 93) 3 = 1395186 ∧ subtotal 2 (demand 2 93) 4 = 1274480 ∧ subtotal 2 (demand 2 93) 5 = 1154450 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r6 : subtotal 2 (demand 2 93) 6 = 1035198 ∧ subtotal 2 (demand 2 93) 7 = 916946 ∧ subtotal 2 (demand 2 93) 8 = 800036 ∧ subtotal 2 (demand 2 93) 9 = 688290 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r10 : subtotal 2 (demand 2 93) 10 = 579227 ∧ subtotal 2 (demand 2 93) 11 = 477131 ∧ subtotal 2 (demand 2 93) 12 = 379607 ∧ subtotal 2 (demand 2 93) 13 = 291447 ∧ subtotal 2 (demand 2 93) 14 = 210340 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r15 : subtotal 2 (demand 2 93) 15 = 141606 ∧ subtotal 2 (demand 2 93) 16 = 0 ∧ subtotal 2 (demand 2 93) 17 = 0 ∧ subtotal 2 (demand 2 93) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_5 (d : ℕ) := ([1762140,1638818,1516586,1395186,1274480,1154450,1035198,916946,800036,688290,579227,477131,379607,291447,210340,141606,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_5 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 93) d = data2_5 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_5r0
  · exact data2_5r1
  · exact data2_5r2
  · exact data2_5r3.1
  · exact data2_5r3.2.1
  · exact data2_5r3.2.2
  · exact data2_5r6.1
  · exact data2_5r6.2.1
  · exact data2_5r6.2.2.1
  · exact data2_5r6.2.2.2
  · exact data2_5r10.1
  · exact data2_5r10.2.1
  · exact data2_5r10.2.2.1
  · exact data2_5r10.2.2.2.1
  · exact data2_5r10.2.2.2.2
  · exact data2_5r15.1
  · exact data2_5r15.2.1
  · exact data2_5r15.2.2.1
  · exact data2_5r15.2.2.2
private theorem calc2_5 : bill 2 93 = 14261488 := by
  rw [← fee_rows 2 93]
  refine Eq.trans (table 2 (demand 2 93) data2_5 test2_5) ?_
  decide +kernel
theorem layer2 : size 2 = 4483690043202 ∧ total 2 = 17062323 := by
  refine ⟨calc2_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc2_1,calc2_2,calc2_3,calc2_4,calc2_5]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
