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
private theorem data4_0r0 : subtotal 4 (capacity 4) 0 = 515631568338 := by decide +kernel
private theorem data4_0r1 : subtotal 4 (capacity 4) 1 = 461836951482 := by decide +kernel
private theorem data4_0r2 : subtotal 4 (capacity 4) 2 = 410342905056 := by decide +kernel
private theorem data4_0r3 : subtotal 4 (capacity 4) 3 = 361226649894 ∧ subtotal 4 (capacity 4) 4 = 314565406830 ∧ subtotal 4 (capacity 4) 5 = 270436396698 := by decide +kernel
private theorem data4_0r6 : subtotal 4 (capacity 4) 6 = 228916840332 ∧ subtotal 4 (capacity 4) 7 = 190930087650 ∧ subtotal 4 (capacity 4) 8 = 155722248084 ∧ subtotal 4 (capacity 4) 9 = 124231821336 := by decide +kernel
private theorem data4_0r10 : subtotal 4 (capacity 4) 10 = 95690163360 ∧ subtotal 4 (capacity 4) 11 = 71051355630 ∧ subtotal 4 (capacity 4) 12 = 49533789312 ∧ subtotal 4 (capacity 4) 13 = 32110694406 ∧ subtotal 4 (capacity 4) 14 = 0 := by decide +kernel
private theorem data4_0r15 : subtotal 4 (capacity 4) 15 = 0 ∧ subtotal 4 (capacity 4) 16 = 0 := by decide +kernel
private def data4_0 (d : ℕ) := ([515631568338,461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_0 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (capacity 4) d = data4_0 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_0r0
  · exact data4_0r1
  · exact data4_0r2
  · exact data4_0r3.1
  · exact data4_0r3.2.1
  · exact data4_0r3.2.2
  · exact data4_0r6.1
  · exact data4_0r6.2.1
  · exact data4_0r6.2.2.1
  · exact data4_0r6.2.2.2
  · exact data4_0r10.1
  · exact data4_0r10.2.1
  · exact data4_0r10.2.2.1
  · exact data4_0r10.2.2.2.1
  · exact data4_0r10.2.2.2.2
  · exact data4_0r15.1
  · exact data4_0r15.2
private theorem calc4_0 : size 4 = 3282226878408 := by
  rw [← col_rows 4]
  refine Eq.trans (table 4 (capacity 4) data4_0 test4_0) ?_
  decide +kernel
private theorem data4_1r0 : subtotal 4 (demand 4 82) 0 = 1105080 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r1 : subtotal 4 (demand 4 82) 1 = 1017536 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r2 : subtotal 4 (demand 4 82) 2 = 931109 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r3 : subtotal 4 (demand 4 82) 3 = 845495 ∧ subtotal 4 (demand 4 82) 4 = 760510 ∧ subtotal 4 (demand 4 82) 5 = 676090 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r6 : subtotal 4 (demand 4 82) 6 = 592292 ∧ subtotal 4 (demand 4 82) 7 = 511839 ∧ subtotal 4 (demand 4 82) 8 = 432773 ∧ subtotal 4 (demand 4 82) 9 = 358276 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r10 : subtotal 4 (demand 4 82) 10 = 286525 ∧ subtotal 4 (demand 4 82) 11 = 221179 ∧ subtotal 4 (demand 4 82) 12 = 160532 ∧ subtotal 4 (demand 4 82) 13 = 108738 ∧ subtotal 4 (demand 4 82) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r15 : subtotal 4 (demand 4 82) 15 = 0 ∧ subtotal 4 (demand 4 82) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_1 (d : ℕ) := ([1105080,1017536,931109,845495,760510,676090,592292,511839,432773,358276,286525,221179,160532,108738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_1 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 82) d = data4_1 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_1r0
  · exact data4_1r1
  · exact data4_1r2
  · exact data4_1r3.1
  · exact data4_1r3.2.1
  · exact data4_1r3.2.2
  · exact data4_1r6.1
  · exact data4_1r6.2.1
  · exact data4_1r6.2.2.1
  · exact data4_1r6.2.2.2
  · exact data4_1r10.1
  · exact data4_1r10.2.1
  · exact data4_1r10.2.2.1
  · exact data4_1r10.2.2.2.1
  · exact data4_1r10.2.2.2.2
  · exact data4_1r15.1
  · exact data4_1r15.2
private theorem calc4_1 : bill 4 82 = 8007974 := by
  rw [← fee_rows 4 82]
  refine Eq.trans (table 4 (demand 4 82) data4_1 test4_1) ?_
  decide +kernel
private theorem data4_2r0 : subtotal 4 (demand 4 102) 0 = 1908745 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r1 : subtotal 4 (demand 4 102) 1 = 1753786 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r2 : subtotal 4 (demand 4 102) 2 = 1599444 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r3 : subtotal 4 (demand 4 102) 3 = 1445935 ∧ subtotal 4 (demand 4 102) 4 = 1293595 ∧ subtotal 4 (demand 4 102) 5 = 1142880 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r6 : subtotal 4 (demand 4 102) 6 = 994366 ∧ subtotal 4 (demand 4 102) 7 = 852874 ∧ subtotal 4 (demand 4 102) 8 = 715428 ∧ subtotal 4 (demand 4 102) 9 = 587336 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r10 : subtotal 4 (demand 4 102) 10 = 465665 ∧ subtotal 4 (demand 4 102) 11 = 356229 ∧ subtotal 4 (demand 4 102) 12 = 256132 ∧ subtotal 4 (demand 4 102) 13 = 171738 ∧ subtotal 4 (demand 4 102) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r15 : subtotal 4 (demand 4 102) 15 = 0 ∧ subtotal 4 (demand 4 102) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_2 (d : ℕ) := ([1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_2 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 102) d = data4_2 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_2r0
  · exact data4_2r1
  · exact data4_2r2
  · exact data4_2r3.1
  · exact data4_2r3.2.1
  · exact data4_2r3.2.2
  · exact data4_2r6.1
  · exact data4_2r6.2.1
  · exact data4_2r6.2.2.1
  · exact data4_2r6.2.2.2
  · exact data4_2r10.1
  · exact data4_2r10.2.1
  · exact data4_2r10.2.2.1
  · exact data4_2r10.2.2.2.1
  · exact data4_2r10.2.2.2.2
  · exact data4_2r15.1
  · exact data4_2r15.2
private theorem calc4_2 : bill 4 102 = 13544153 := by
  rw [← fee_rows 4 102]
  refine Eq.trans (table 4 (demand 4 102) data4_2 test4_2) ?_
  decide +kernel
private theorem data4_3r0 : subtotal 4 (demand 4 98) 0 = 1728382 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r1 : subtotal 4 (demand 4 98) 1 = 1588978 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r2 : subtotal 4 (demand 4 98) 2 = 1450195 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r3 : subtotal 4 (demand 4 98) 3 = 1312145 ∧ subtotal 4 (demand 4 98) 4 = 1175060 ∧ subtotal 4 (demand 4 98) 5 = 1039292 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r6 : subtotal 4 (demand 4 98) 6 = 905313 ∧ subtotal 4 (demand 4 98) 7 = 777490 ∧ subtotal 4 (demand 4 98) 8 = 653077 ∧ subtotal 4 (demand 4 98) 9 = 536916 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r10 : subtotal 4 (demand 4 98) 10 = 426317 ∧ subtotal 4 (demand 4 98) 11 = 326627 ∧ subtotal 4 (demand 4 98) 12 = 235220 ∧ subtotal 4 (demand 4 98) 13 = 157986 ∧ subtotal 4 (demand 4 98) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r15 : subtotal 4 (demand 4 98) 15 = 0 ∧ subtotal 4 (demand 4 98) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_3 (d : ℕ) := ([1728382,1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_3 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 98) d = data4_3 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_3r0
  · exact data4_3r1
  · exact data4_3r2
  · exact data4_3r3.1
  · exact data4_3r3.2.1
  · exact data4_3r3.2.2
  · exact data4_3r6.1
  · exact data4_3r6.2.1
  · exact data4_3r6.2.2.1
  · exact data4_3r6.2.2.2
  · exact data4_3r10.1
  · exact data4_3r10.2.1
  · exact data4_3r10.2.2.1
  · exact data4_3r10.2.2.2.1
  · exact data4_3r10.2.2.2.2
  · exact data4_3r15.1
  · exact data4_3r15.2
private theorem calc4_3 : bill 4 98 = 12312998 := by
  rw [← fee_rows 4 98]
  refine Eq.trans (table 4 (demand 4 98) data4_3 test4_3) ?_
  decide +kernel
private theorem data4_4r0 : subtotal 4 (demand 4 97) 0 = 1684818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r1 : subtotal 4 (demand 4 97) 1 = 1549140 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r2 : subtotal 4 (demand 4 97) 2 = 1414092 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r3 : subtotal 4 (demand 4 97) 3 = 1279760 ∧ subtotal 4 (demand 4 97) 4 = 1146350 ∧ subtotal 4 (demand 4 97) 5 = 1014188 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r6 : subtotal 4 (demand 4 97) 6 = 883720 ∧ subtotal 4 (demand 4 97) 7 = 759202 ∧ subtotal 4 (demand 4 97) 8 = 637943 ∧ subtotal 4 (demand 4 97) 9 = 524671 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r10 : subtotal 4 (demand 4 97) 10 = 416755 ∧ subtotal 4 (demand 4 97) 11 = 319429 ∧ subtotal 4 (demand 4 97) 12 = 230132 ∧ subtotal 4 (demand 4 97) 13 = 154638 ∧ subtotal 4 (demand 4 97) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r15 : subtotal 4 (demand 4 97) 15 = 0 ∧ subtotal 4 (demand 4 97) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_4 (d : ℕ) := ([1684818,1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_4 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 97) d = data4_4 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_4r0
  · exact data4_4r1
  · exact data4_4r2
  · exact data4_4r3.1
  · exact data4_4r3.2.1
  · exact data4_4r3.2.2
  · exact data4_4r6.1
  · exact data4_4r6.2.1
  · exact data4_4r6.2.2.1
  · exact data4_4r6.2.2.2
  · exact data4_4r10.1
  · exact data4_4r10.2.1
  · exact data4_4r10.2.2.1
  · exact data4_4r10.2.2.2.1
  · exact data4_4r10.2.2.2.2
  · exact data4_4r15.1
  · exact data4_4r15.2
private theorem calc4_4 : bill 4 97 = 12014838 := by
  rw [← fee_rows 4 97]
  refine Eq.trans (table 4 (demand 4 97) data4_4 test4_4) ?_
  decide +kernel
private theorem data4_5r0 : subtotal 4 (demand 4 93) 0 = 1516586 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r1 : subtotal 4 (demand 4 93) 1 = 1395186 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r2 : subtotal 4 (demand 4 93) 2 = 1274480 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r3 : subtotal 4 (demand 4 93) 3 = 1154450 ∧ subtotal 4 (demand 4 93) 4 = 1035198 ∧ subtotal 4 (demand 4 93) 5 = 916946 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r6 : subtotal 4 (demand 4 93) 6 = 800036 ∧ subtotal 4 (demand 4 93) 7 = 688290 ∧ subtotal 4 (demand 4 93) 8 = 579227 ∧ subtotal 4 (demand 4 93) 9 = 477131 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r10 : subtotal 4 (demand 4 93) 10 = 379607 ∧ subtotal 4 (demand 4 93) 11 = 291447 ∧ subtotal 4 (demand 4 93) 12 = 210340 ∧ subtotal 4 (demand 4 93) 13 = 141606 ∧ subtotal 4 (demand 4 93) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r15 : subtotal 4 (demand 4 93) 15 = 0 ∧ subtotal 4 (demand 4 93) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_5 (d : ℕ) := ([1516586,1395186,1274480,1154450,1035198,916946,800036,688290,579227,477131,379607,291447,210340,141606,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_5 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 93) d = data4_5 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_5r0
  · exact data4_5r1
  · exact data4_5r2
  · exact data4_5r3.1
  · exact data4_5r3.2.1
  · exact data4_5r3.2.2
  · exact data4_5r6.1
  · exact data4_5r6.2.1
  · exact data4_5r6.2.2.1
  · exact data4_5r6.2.2.2
  · exact data4_5r10.1
  · exact data4_5r10.2.1
  · exact data4_5r10.2.2.1
  · exact data4_5r10.2.2.2.1
  · exact data4_5r10.2.2.2.2
  · exact data4_5r15.1
  · exact data4_5r15.2
private theorem calc4_5 : bill 4 93 = 10860530 := by
  rw [← fee_rows 4 93]
  refine Eq.trans (table 4 (demand 4 93) data4_5 test4_5) ?_
  decide +kernel
private theorem data4_6r0 : subtotal 4 (demand 4 92) 0 = 1476050 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r1 : subtotal 4 (demand 4 92) 1 = 1358061 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r2 : subtotal 4 (demand 4 92) 2 = 1240789 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r3 : subtotal 4 (demand 4 92) 3 = 1124190 ∧ subtotal 4 (demand 4 92) 4 = 1008340 ∧ subtotal 4 (demand 4 92) 5 = 893435 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r6 : subtotal 4 (demand 4 92) 6 = 779791 ∧ subtotal 4 (demand 4 92) 7 = 671124 ∧ subtotal 4 (demand 4 92) 8 = 565003 ∧ subtotal 4 (demand 4 92) 9 = 465606 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r10 : subtotal 4 (demand 4 92) 10 = 370595 ∧ subtotal 4 (demand 4 92) 11 = 284654 ∧ subtotal 4 (demand 4 92) 12 = 205532 ∧ subtotal 4 (demand 4 92) 13 = 138438 ∧ subtotal 4 (demand 4 92) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r15 : subtotal 4 (demand 4 92) 15 = 0 ∧ subtotal 4 (demand 4 92) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_6 (d : ℕ) := ([1476050,1358061,1240789,1124190,1008340,893435,779791,671124,565003,465606,370595,284654,205532,138438,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_6 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 92) d = data4_6 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_6r0
  · exact data4_6r1
  · exact data4_6r2
  · exact data4_6r3.1
  · exact data4_6r3.2.1
  · exact data4_6r3.2.2
  · exact data4_6r6.1
  · exact data4_6r6.2.1
  · exact data4_6r6.2.2.1
  · exact data4_6r6.2.2.2
  · exact data4_6r10.1
  · exact data4_6r10.2.1
  · exact data4_6r10.2.2.1
  · exact data4_6r10.2.2.2.1
  · exact data4_6r10.2.2.2.2
  · exact data4_6r15.1
  · exact data4_6r15.2
private theorem calc4_6 : bill 4 92 = 10581608 := by
  rw [← fee_rows 4 92]
  refine Eq.trans (table 4 (demand 4 92) data4_6 test4_6) ?_
  decide +kernel
private theorem data4_7r0 : subtotal 4 (demand 4 88) 0 = 1320157 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r1 : subtotal 4 (demand 4 88) 1 = 1215143 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r2 : subtotal 4 (demand 4 88) 2 = 1110970 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r3 : subtotal 4 (demand 4 88) 3 = 1007490 ∧ subtotal 4 (demand 4 88) 4 = 904675 ∧ subtotal 4 (demand 4 88) 5 = 802617 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r6 : subtotal 4 (demand 4 88) 6 = 701528 ∧ subtotal 4 (demand 4 88) 7 = 604710 ∧ subtotal 4 (demand 4 88) 8 = 509927 ∧ subtotal 4 (demand 4 88) 9 = 420946 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r10 : subtotal 4 (demand 4 88) 10 = 335647 ∧ subtotal 4 (demand 4 88) 11 = 258292 ∧ subtotal 4 (demand 4 88) 12 = 186860 ∧ subtotal 4 (demand 4 88) 13 = 126126 ∧ subtotal 4 (demand 4 88) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r15 : subtotal 4 (demand 4 88) 15 = 0 ∧ subtotal 4 (demand 4 88) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_7 (d : ℕ) := ([1320157,1215143,1110970,1007490,904675,802617,701528,604710,509927,420946,335647,258292,186860,126126,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_7 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 88) d = data4_7 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_7r0
  · exact data4_7r1
  · exact data4_7r2
  · exact data4_7r3.1
  · exact data4_7r3.2.1
  · exact data4_7r3.2.2
  · exact data4_7r6.1
  · exact data4_7r6.2.1
  · exact data4_7r6.2.2.1
  · exact data4_7r6.2.2.2
  · exact data4_7r10.1
  · exact data4_7r10.2.1
  · exact data4_7r10.2.2.1
  · exact data4_7r10.2.2.2.1
  · exact data4_7r10.2.2.2.2
  · exact data4_7r15.1
  · exact data4_7r15.2
private theorem calc4_7 : bill 4 88 = 9505088 := by
  rw [← fee_rows 4 88]
  refine Eq.trans (table 4 (demand 4 88) data4_7 test4_7) ?_
  decide +kernel
private theorem data4_8r0 : subtotal 4 (demand 4 87) 0 = 1282750 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r1 : subtotal 4 (demand 4 87) 1 = 1180812 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r2 : subtotal 4 (demand 4 87) 2 = 1079754 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r3 : subtotal 4 (demand 4 87) 3 = 979402 ∧ subtotal 4 (demand 4 87) 4 = 879702 ∧ subtotal 4 (demand 4 87) 5 = 780720 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r6 : subtotal 4 (demand 4 87) 6 = 682642 ∧ subtotal 4 (demand 4 87) 7 = 588669 ∧ subtotal 4 (demand 4 87) 8 = 496613 ∧ subtotal 4 (demand 4 87) 9 = 410141 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r10 : subtotal 4 (demand 4 87) 10 = 327185 ∧ subtotal 4 (demand 4 87) 11 = 251904 ∧ subtotal 4 (demand 4 87) 12 = 182332 ∧ subtotal 4 (demand 4 87) 13 = 123138 ∧ subtotal 4 (demand 4 87) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r15 : subtotal 4 (demand 4 87) 15 = 0 ∧ subtotal 4 (demand 4 87) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_8 (d : ℕ) := ([1282750,1180812,1079754,979402,879702,780720,682642,588669,496613,410141,327185,251904,182332,123138,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_8 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 87) d = data4_8 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_8r0
  · exact data4_8r1
  · exact data4_8r2
  · exact data4_8r3.1
  · exact data4_8r3.2.1
  · exact data4_8r3.2.2
  · exact data4_8r6.1
  · exact data4_8r6.2.1
  · exact data4_8r6.2.2.1
  · exact data4_8r6.2.2.2
  · exact data4_8r10.1
  · exact data4_8r10.2.1
  · exact data4_8r10.2.2.1
  · exact data4_8r10.2.2.2.1
  · exact data4_8r10.2.2.2.2
  · exact data4_8r15.1
  · exact data4_8r15.2
private theorem calc4_8 : bill 4 87 = 9245764 := by
  rw [← fee_rows 4 87]
  refine Eq.trans (table 4 (demand 4 87) data4_8 test4_8) ?_
  decide +kernel
private theorem data4_9r0 : subtotal 4 (demand 4 83) 0 = 1139358 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r1 : subtotal 4 (demand 4 83) 1 = 1049068 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r2 : subtotal 4 (demand 4 83) 2 = 959842 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r3 : subtotal 4 (demand 4 83) 3 = 871402 ∧ subtotal 4 (demand 4 83) 4 = 783590 ∧ subtotal 4 (demand 4 83) 5 = 696368 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r6 : subtotal 4 (demand 4 83) 6 = 609818 ∧ subtotal 4 (demand 4 83) 7 = 526755 ∧ subtotal 4 (demand 4 83) 8 = 445177 ∧ subtotal 4 (demand 4 83) 9 = 368361 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r10 : subtotal 4 (demand 4 83) 10 = 294437 ∧ subtotal 4 (demand 4 83) 11 = 227162 ∧ subtotal 4 (demand 4 83) 12 = 164780 ∧ subtotal 4 (demand 4 83) 13 = 111546 ∧ subtotal 4 (demand 4 83) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r15 : subtotal 4 (demand 4 83) 15 = 0 ∧ subtotal 4 (demand 4 83) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_9 (d : ℕ) := ([1139358,1049068,959842,871402,783590,696368,609818,526755,445177,368361,294437,227162,164780,111546,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_9 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 83) d = data4_9 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_9r0
  · exact data4_9r1
  · exact data4_9r2
  · exact data4_9r3.1
  · exact data4_9r3.2.1
  · exact data4_9r3.2.2
  · exact data4_9r6.1
  · exact data4_9r6.2.1
  · exact data4_9r6.2.2.1
  · exact data4_9r6.2.2.2
  · exact data4_9r10.1
  · exact data4_9r10.2.1
  · exact data4_9r10.2.2.1
  · exact data4_9r10.2.2.2.1
  · exact data4_9r10.2.2.2.2
  · exact data4_9r15.1
  · exact data4_9r15.2
private theorem calc4_9 : bill 4 83 = 8247664 := by
  rw [← fee_rows 4 83]
  refine Eq.trans (table 4 (demand 4 83) data4_9 test4_9) ?_
  decide +kernel
theorem layer4 : size 4 = 3282226878408 ∧ total 4 = 12468057 := by
  refine ⟨calc4_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc4_1,calc4_2,calc4_3,calc4_4,calc4_5,calc4_6,calc4_7,calc4_8,calc4_9]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
