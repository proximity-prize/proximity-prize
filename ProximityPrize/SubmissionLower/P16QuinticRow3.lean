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
private theorem data3_0r0 : subtotal 3 (capacity 3) 0 = 571649534790 := by decide +kernel
private theorem data3_0r1 : subtotal 3 (capacity 3) 1 = 515631568338 := by decide +kernel
private theorem data3_0r2 : subtotal 3 (capacity 3) 2 = 461836951482 := by decide +kernel
private theorem data3_0r3 : subtotal 3 (capacity 3) 3 = 410342905056 ∧ subtotal 3 (capacity 3) 4 = 361226649894 ∧ subtotal 3 (capacity 3) 5 = 314565406830 := by decide +kernel
private theorem data3_0r6 : subtotal 3 (capacity 3) 6 = 270436396698 ∧ subtotal 3 (capacity 3) 7 = 228916840332 ∧ subtotal 3 (capacity 3) 8 = 190930087650 ∧ subtotal 3 (capacity 3) 9 = 155722248084 := by decide +kernel
private theorem data3_0r10 : subtotal 3 (capacity 3) 10 = 124231821336 ∧ subtotal 3 (capacity 3) 11 = 95690163360 ∧ subtotal 3 (capacity 3) 12 = 71051355630 ∧ subtotal 3 (capacity 3) 13 = 49533789312 ∧ subtotal 3 (capacity 3) 14 = 32110694406 := by decide +kernel
private theorem data3_0r15 : subtotal 3 (capacity 3) 15 = 0 ∧ subtotal 3 (capacity 3) 16 = 0 ∧ subtotal 3 (capacity 3) 17 = 0 := by decide +kernel
private def data3_0 (d : ℕ) := ([571649534790,515631568338,461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_0 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (capacity 3) d = data3_0 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_0r0
  · exact data3_0r1
  · exact data3_0r2
  · exact data3_0r3.1
  · exact data3_0r3.2.1
  · exact data3_0r3.2.2
  · exact data3_0r6.1
  · exact data3_0r6.2.1
  · exact data3_0r6.2.2.1
  · exact data3_0r6.2.2.2
  · exact data3_0r10.1
  · exact data3_0r10.2.1
  · exact data3_0r10.2.2.1
  · exact data3_0r10.2.2.2.1
  · exact data3_0r10.2.2.2.2
  · exact data3_0r15.1
  · exact data3_0r15.2.1
  · exact data3_0r15.2.2
private theorem calc3_0 : size 3 = 3853876413198 := by
  rw [← col_rows 3]
  refine Eq.trans (table 3 (capacity 3) data3_0 test3_0) ?_
  decide +kernel
private theorem data3_1r0 : subtotal 3 (demand 3 87) 0 = 1385862 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r1 : subtotal 3 (demand 3 87) 1 = 1282750 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r2 : subtotal 3 (demand 3 87) 2 = 1180812 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r3 : subtotal 3 (demand 3 87) 3 = 1079754 ∧ subtotal 3 (demand 3 87) 4 = 979402 ∧ subtotal 3 (demand 3 87) 5 = 879702 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r6 : subtotal 3 (demand 3 87) 6 = 780720 ∧ subtotal 3 (demand 3 87) 7 = 682642 ∧ subtotal 3 (demand 3 87) 8 = 588669 ∧ subtotal 3 (demand 3 87) 9 = 496613 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r10 : subtotal 3 (demand 3 87) 10 = 410141 ∧ subtotal 3 (demand 3 87) 11 = 327185 ∧ subtotal 3 (demand 3 87) 12 = 251904 ∧ subtotal 3 (demand 3 87) 13 = 182332 ∧ subtotal 3 (demand 3 87) 14 = 123138 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r15 : subtotal 3 (demand 3 87) 15 = 0 ∧ subtotal 3 (demand 3 87) 16 = 0 ∧ subtotal 3 (demand 3 87) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_1 (d : ℕ) := ([1385862,1282750,1180812,1079754,979402,879702,780720,682642,588669,496613,410141,327185,251904,182332,123138,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_1 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 87) d = data3_1 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_1r0
  · exact data3_1r1
  · exact data3_1r2
  · exact data3_1r3.1
  · exact data3_1r3.2.1
  · exact data3_1r3.2.2
  · exact data3_1r6.1
  · exact data3_1r6.2.1
  · exact data3_1r6.2.2.1
  · exact data3_1r6.2.2.2
  · exact data3_1r10.1
  · exact data3_1r10.2.1
  · exact data3_1r10.2.2.1
  · exact data3_1r10.2.2.2.1
  · exact data3_1r10.2.2.2.2
  · exact data3_1r15.1
  · exact data3_1r15.2.1
  · exact data3_1r15.2.2
private theorem calc3_1 : bill 3 87 = 10631626 := by
  rw [← fee_rows 3 87]
  refine Eq.trans (table 3 (demand 3 87) data3_1 test3_1) ?_
  decide +kernel
private theorem data3_2r0 : subtotal 3 (demand 3 102) 0 = 2064225 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r1 : subtotal 3 (demand 3 102) 1 = 1908745 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r2 : subtotal 3 (demand 3 102) 2 = 1753786 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r3 : subtotal 3 (demand 3 102) 3 = 1599444 ∧ subtotal 3 (demand 3 102) 4 = 1445935 ∧ subtotal 3 (demand 3 102) 5 = 1293595 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r6 : subtotal 3 (demand 3 102) 6 = 1142880 ∧ subtotal 3 (demand 3 102) 7 = 994366 ∧ subtotal 3 (demand 3 102) 8 = 852874 ∧ subtotal 3 (demand 3 102) 9 = 715428 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r10 : subtotal 3 (demand 3 102) 10 = 587336 ∧ subtotal 3 (demand 3 102) 11 = 465665 ∧ subtotal 3 (demand 3 102) 12 = 356229 ∧ subtotal 3 (demand 3 102) 13 = 256132 ∧ subtotal 3 (demand 3 102) 14 = 171738 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r15 : subtotal 3 (demand 3 102) 15 = 0 ∧ subtotal 3 (demand 3 102) 16 = 0 ∧ subtotal 3 (demand 3 102) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_2 (d : ℕ) := ([2064225,1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_2 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 102) d = data3_2 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_2r0
  · exact data3_2r1
  · exact data3_2r2
  · exact data3_2r3.1
  · exact data3_2r3.2.1
  · exact data3_2r3.2.2
  · exact data3_2r6.1
  · exact data3_2r6.2.1
  · exact data3_2r6.2.2.1
  · exact data3_2r6.2.2.2
  · exact data3_2r10.1
  · exact data3_2r10.2.1
  · exact data3_2r10.2.2.1
  · exact data3_2r10.2.2.2.1
  · exact data3_2r10.2.2.2.2
  · exact data3_2r15.1
  · exact data3_2r15.2.1
  · exact data3_2r15.2.2
private theorem calc3_2 : bill 3 102 = 15608378 := by
  rw [← fee_rows 3 102]
  refine Eq.trans (table 3 (demand 3 102) data3_2 test3_2) ?_
  decide +kernel
private theorem data3_3r0 : subtotal 3 (demand 3 98) 0 = 1868415 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r1 : subtotal 3 (demand 3 98) 1 = 1728382 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r2 : subtotal 3 (demand 3 98) 2 = 1588978 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r3 : subtotal 3 (demand 3 98) 3 = 1450195 ∧ subtotal 3 (demand 3 98) 4 = 1312145 ∧ subtotal 3 (demand 3 98) 5 = 1175060 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r6 : subtotal 3 (demand 3 98) 6 = 1039292 ∧ subtotal 3 (demand 3 98) 7 = 905313 ∧ subtotal 3 (demand 3 98) 8 = 777490 ∧ subtotal 3 (demand 3 98) 9 = 653077 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r10 : subtotal 3 (demand 3 98) 10 = 536916 ∧ subtotal 3 (demand 3 98) 11 = 426317 ∧ subtotal 3 (demand 3 98) 12 = 326627 ∧ subtotal 3 (demand 3 98) 13 = 235220 ∧ subtotal 3 (demand 3 98) 14 = 157986 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r15 : subtotal 3 (demand 3 98) 15 = 0 ∧ subtotal 3 (demand 3 98) 16 = 0 ∧ subtotal 3 (demand 3 98) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_3 (d : ℕ) := ([1868415,1728382,1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_3 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 98) d = data3_3 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_3r0
  · exact data3_3r1
  · exact data3_3r2
  · exact data3_3r3.1
  · exact data3_3r3.2.1
  · exact data3_3r3.2.2
  · exact data3_3r6.1
  · exact data3_3r6.2.1
  · exact data3_3r6.2.2.1
  · exact data3_3r6.2.2.2
  · exact data3_3r10.1
  · exact data3_3r10.2.1
  · exact data3_3r10.2.2.1
  · exact data3_3r10.2.2.2.1
  · exact data3_3r10.2.2.2.2
  · exact data3_3r15.1
  · exact data3_3r15.2.1
  · exact data3_3r15.2.2
private theorem calc3_3 : bill 3 98 = 14181413 := by
  rw [← fee_rows 3 98]
  refine Eq.trans (table 3 (demand 3 98) data3_3 test3_3) ?_
  decide +kernel
private theorem data3_4r0 : subtotal 3 (demand 3 97) 0 = 1821160 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r1 : subtotal 3 (demand 3 97) 1 = 1684818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r2 : subtotal 3 (demand 3 97) 2 = 1549140 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r3 : subtotal 3 (demand 3 97) 3 = 1414092 ∧ subtotal 3 (demand 3 97) 4 = 1279760 ∧ subtotal 3 (demand 3 97) 5 = 1146350 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r6 : subtotal 3 (demand 3 97) 6 = 1014188 ∧ subtotal 3 (demand 3 97) 7 = 883720 ∧ subtotal 3 (demand 3 97) 8 = 759202 ∧ subtotal 3 (demand 3 97) 9 = 637943 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r10 : subtotal 3 (demand 3 97) 10 = 524671 ∧ subtotal 3 (demand 3 97) 11 = 416755 ∧ subtotal 3 (demand 3 97) 12 = 319429 ∧ subtotal 3 (demand 3 97) 13 = 230132 ∧ subtotal 3 (demand 3 97) 14 = 154638 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r15 : subtotal 3 (demand 3 97) 15 = 0 ∧ subtotal 3 (demand 3 97) 16 = 0 ∧ subtotal 3 (demand 3 97) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_4 (d : ℕ) := ([1821160,1684818,1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_4 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 97) d = data3_4 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_4r0
  · exact data3_4r1
  · exact data3_4r2
  · exact data3_4r3.1
  · exact data3_4r3.2.1
  · exact data3_4r3.2.2
  · exact data3_4r6.1
  · exact data3_4r6.2.1
  · exact data3_4r6.2.2.1
  · exact data3_4r6.2.2.2
  · exact data3_4r10.1
  · exact data3_4r10.2.1
  · exact data3_4r10.2.2.1
  · exact data3_4r10.2.2.2.1
  · exact data3_4r10.2.2.2.2
  · exact data3_4r15.1
  · exact data3_4r15.2.1
  · exact data3_4r15.2.2
private theorem calc3_4 : bill 3 97 = 13835998 := by
  rw [← fee_rows 3 97]
  refine Eq.trans (table 3 (demand 3 97) data3_4 test3_4) ?_
  decide +kernel
private theorem data3_5r0 : subtotal 3 (demand 3 93) 0 = 1638818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r1 : subtotal 3 (demand 3 93) 1 = 1516586 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r2 : subtotal 3 (demand 3 93) 2 = 1395186 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r3 : subtotal 3 (demand 3 93) 3 = 1274480 ∧ subtotal 3 (demand 3 93) 4 = 1154450 ∧ subtotal 3 (demand 3 93) 5 = 1035198 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r6 : subtotal 3 (demand 3 93) 6 = 916946 ∧ subtotal 3 (demand 3 93) 7 = 800036 ∧ subtotal 3 (demand 3 93) 8 = 688290 ∧ subtotal 3 (demand 3 93) 9 = 579227 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r10 : subtotal 3 (demand 3 93) 10 = 477131 ∧ subtotal 3 (demand 3 93) 11 = 379607 ∧ subtotal 3 (demand 3 93) 12 = 291447 ∧ subtotal 3 (demand 3 93) 13 = 210340 ∧ subtotal 3 (demand 3 93) 14 = 141606 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r15 : subtotal 3 (demand 3 93) 15 = 0 ∧ subtotal 3 (demand 3 93) 16 = 0 ∧ subtotal 3 (demand 3 93) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_5 (d : ℕ) := ([1638818,1516586,1395186,1274480,1154450,1035198,916946,800036,688290,579227,477131,379607,291447,210340,141606,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_5 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 93) d = data3_5 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_5r0
  · exact data3_5r1
  · exact data3_5r2
  · exact data3_5r3.1
  · exact data3_5r3.2.1
  · exact data3_5r3.2.2
  · exact data3_5r6.1
  · exact data3_5r6.2.1
  · exact data3_5r6.2.2.1
  · exact data3_5r6.2.2.2
  · exact data3_5r10.1
  · exact data3_5r10.2.1
  · exact data3_5r10.2.2.1
  · exact data3_5r10.2.2.2.1
  · exact data3_5r10.2.2.2.2
  · exact data3_5r15.1
  · exact data3_5r15.2.1
  · exact data3_5r15.2.2
private theorem calc3_5 : bill 3 93 = 12499348 := by
  rw [← fee_rows 3 93]
  refine Eq.trans (table 3 (demand 3 93) data3_5 test3_5) ?_
  decide +kernel
private theorem data3_6r0 : subtotal 3 (demand 3 92) 0 = 1594920 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r1 : subtotal 3 (demand 3 92) 1 = 1476050 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r2 : subtotal 3 (demand 3 92) 2 = 1358061 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r3 : subtotal 3 (demand 3 92) 3 = 1240789 ∧ subtotal 3 (demand 3 92) 4 = 1124190 ∧ subtotal 3 (demand 3 92) 5 = 1008340 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r6 : subtotal 3 (demand 3 92) 6 = 893435 ∧ subtotal 3 (demand 3 92) 7 = 779791 ∧ subtotal 3 (demand 3 92) 8 = 671124 ∧ subtotal 3 (demand 3 92) 9 = 565003 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r10 : subtotal 3 (demand 3 92) 10 = 465606 ∧ subtotal 3 (demand 3 92) 11 = 370595 ∧ subtotal 3 (demand 3 92) 12 = 284654 ∧ subtotal 3 (demand 3 92) 13 = 205532 ∧ subtotal 3 (demand 3 92) 14 = 138438 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r15 : subtotal 3 (demand 3 92) 15 = 0 ∧ subtotal 3 (demand 3 92) 16 = 0 ∧ subtotal 3 (demand 3 92) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_6 (d : ℕ) := ([1594920,1476050,1358061,1240789,1124190,1008340,893435,779791,671124,565003,465606,370595,284654,205532,138438,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_6 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 92) d = data3_6 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_6r0
  · exact data3_6r1
  · exact data3_6r2
  · exact data3_6r3.1
  · exact data3_6r3.2.1
  · exact data3_6r3.2.2
  · exact data3_6r6.1
  · exact data3_6r6.2.1
  · exact data3_6r6.2.2.1
  · exact data3_6r6.2.2.2
  · exact data3_6r10.1
  · exact data3_6r10.2.1
  · exact data3_6r10.2.2.1
  · exact data3_6r10.2.2.2.1
  · exact data3_6r10.2.2.2.2
  · exact data3_6r15.1
  · exact data3_6r15.2.1
  · exact data3_6r15.2.2
private theorem calc3_6 : bill 3 92 = 12176528 := by
  rw [← fee_rows 3 92]
  refine Eq.trans (table 3 (demand 3 92) data3_6 test3_6) ?_
  decide +kernel
private theorem data3_7r0 : subtotal 3 (demand 3 88) 0 = 1426280 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r1 : subtotal 3 (demand 3 88) 1 = 1320157 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r2 : subtotal 3 (demand 3 88) 2 = 1215143 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r3 : subtotal 3 (demand 3 88) 3 = 1110970 ∧ subtotal 3 (demand 3 88) 4 = 1007490 ∧ subtotal 3 (demand 3 88) 5 = 904675 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r6 : subtotal 3 (demand 3 88) 6 = 802617 ∧ subtotal 3 (demand 3 88) 7 = 701528 ∧ subtotal 3 (demand 3 88) 8 = 604710 ∧ subtotal 3 (demand 3 88) 9 = 509927 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r10 : subtotal 3 (demand 3 88) 10 = 420946 ∧ subtotal 3 (demand 3 88) 11 = 335647 ∧ subtotal 3 (demand 3 88) 12 = 258292 ∧ subtotal 3 (demand 3 88) 13 = 186860 ∧ subtotal 3 (demand 3 88) 14 = 126126 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r15 : subtotal 3 (demand 3 88) 15 = 0 ∧ subtotal 3 (demand 3 88) 16 = 0 ∧ subtotal 3 (demand 3 88) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_7 (d : ℕ) := ([1426280,1320157,1215143,1110970,1007490,904675,802617,701528,604710,509927,420946,335647,258292,186860,126126,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_7 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 88) d = data3_7 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_7r0
  · exact data3_7r1
  · exact data3_7r2
  · exact data3_7r3.1
  · exact data3_7r3.2.1
  · exact data3_7r3.2.2
  · exact data3_7r6.1
  · exact data3_7r6.2.1
  · exact data3_7r6.2.2.1
  · exact data3_7r6.2.2.2
  · exact data3_7r10.1
  · exact data3_7r10.2.1
  · exact data3_7r10.2.2.1
  · exact data3_7r10.2.2.2.1
  · exact data3_7r10.2.2.2.2
  · exact data3_7r15.1
  · exact data3_7r15.2.1
  · exact data3_7r15.2.2
private theorem calc3_7 : bill 3 88 = 10931368 := by
  rw [← fee_rows 3 88]
  refine Eq.trans (table 3 (demand 3 88) data3_7 test3_7) ?_
  decide +kernel
theorem layer3 : size 3 = 3853876413198 ∧ total 3 = 14640401 := by
  refine ⟨calc3_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc3_1,calc3_2,calc3_3,calc3_4,calc3_5,calc3_6,calc3_7]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
