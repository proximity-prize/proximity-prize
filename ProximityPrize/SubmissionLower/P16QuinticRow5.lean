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
private theorem data5_0r0 : subtotal 5 (capacity 5) 0 = 461773605402 := by decide +kernel
private theorem data5_0r1 : subtotal 5 (capacity 5) 1 = 410286670416 := by decide +kernel
private theorem data5_0r2 : subtotal 5 (capacity 5) 2 = 361177204374 := by decide +kernel
private theorem data5_0r3 : subtotal 5 (capacity 5) 3 = 314522413830 ∧ subtotal 5 (capacity 5) 4 = 270399505338 ∧ subtotal 5 (capacity 5) 5 = 228885685452 := by decide +kernel
private theorem data5_0r6 : subtotal 5 (capacity 5) 6 = 190904174550 ∧ subtotal 5 (capacity 5) 7 = 155701182024 ∧ subtotal 5 (capacity 5) 8 = 124215077016 ∧ subtotal 5 (capacity 5) 9 = 95677316460 := by decide +kernel
private theorem data5_0r10 : subtotal 5 (capacity 5) 10 = 71041854330 ∧ subtotal 5 (capacity 5) 11 = 49527191952 ∧ subtotal 5 (capacity 5) 12 = 32106434886 ∧ subtotal 5 (capacity 5) 13 = 0 ∧ subtotal 5 (capacity 5) 14 = 0 := by decide +kernel
private theorem data5_0r15 : subtotal 5 (capacity 5) 15 = 0 := by decide +kernel
private def data5_0 (d : ℕ) := ([461773605402,410286670416,361177204374,314522413830,270399505338,228885685452,190904174550,155701182024,124215077016,95677316460,71041854330,49527191952,32106434886,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_0 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (capacity 5) d = data5_0 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_0r0
  · exact data5_0r1
  · exact data5_0r2
  · exact data5_0r3.1
  · exact data5_0r3.2.1
  · exact data5_0r3.2.2
  · exact data5_0r6.1
  · exact data5_0r6.2.1
  · exact data5_0r6.2.2.1
  · exact data5_0r6.2.2.2
  · exact data5_0r10.1
  · exact data5_0r10.2.1
  · exact data5_0r10.2.2.1
  · exact data5_0r10.2.2.2.1
  · exact data5_0r10.2.2.2.2
  · exact data5_0r15
private theorem calc5_0 : size 5 = 2766218316030 := by
  rw [← col_rows 5]
  refine Eq.trans (table 5 (capacity 5) data5_0 test5_0) ?_
  decide +kernel
private theorem data5_1r0 : subtotal 5 (demand 5 77) 0 = 868390 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r1 : subtotal 5 (demand 5 77) 1 = 794972 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r2 : subtotal 5 (demand 5 77) 2 = 722550 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r3 : subtotal 5 (demand 5 77) 3 = 650810 ∧ subtotal 5 (demand 5 77) 4 = 579560 ∧ subtotal 5 (demand 5 77) 5 = 508742 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r6 : subtotal 5 (demand 5 77) 6 = 440634 ∧ subtotal 5 (demand 5 77) 7 = 373483 ∧ subtotal 5 (demand 5 77) 8 = 310011 ∧ subtotal 5 (demand 5 77) 9 = 248615 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r10 : subtotal 5 (demand 5 77) 10 = 192479 ∧ subtotal 5 (demand 5 77) 11 = 140132 ∧ subtotal 5 (demand 5 77) 12 = 95238 ∧ subtotal 5 (demand 5 77) 13 = 0 ∧ subtotal 5 (demand 5 77) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r15 : subtotal 5 (demand 5 77) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_1 (d : ℕ) := ([868390,794972,722550,650810,579560,508742,440634,373483,310011,248615,192479,140132,95238,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_1 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 77) d = data5_1 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_1r0
  · exact data5_1r1
  · exact data5_1r2
  · exact data5_1r3.1
  · exact data5_1r3.2.1
  · exact data5_1r3.2.2
  · exact data5_1r6.1
  · exact data5_1r6.2.1
  · exact data5_1r6.2.2.1
  · exact data5_1r6.2.2.2
  · exact data5_1r10.1
  · exact data5_1r10.2.1
  · exact data5_1r10.2.2.1
  · exact data5_1r10.2.2.2.1
  · exact data5_1r10.2.2.2.2
  · exact data5_1r15
private theorem calc5_1 : bill 5 77 = 5925616 := by
  rw [← fee_rows 5 77]
  refine Eq.trans (table 5 (demand 5 77) data5_1 test5_1) ?_
  decide +kernel
private theorem data5_2r0 : subtotal 5 (demand 5 102) 0 = 1753786 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r1 : subtotal 5 (demand 5 102) 1 = 1599444 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r2 : subtotal 5 (demand 5 102) 2 = 1445935 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r3 : subtotal 5 (demand 5 102) 3 = 1293595 ∧ subtotal 5 (demand 5 102) 4 = 1142880 ∧ subtotal 5 (demand 5 102) 5 = 994366 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r6 : subtotal 5 (demand 5 102) 6 = 852874 ∧ subtotal 5 (demand 5 102) 7 = 715428 ∧ subtotal 5 (demand 5 102) 8 = 587336 ∧ subtotal 5 (demand 5 102) 9 = 465665 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r10 : subtotal 5 (demand 5 102) 10 = 356229 ∧ subtotal 5 (demand 5 102) 11 = 256132 ∧ subtotal 5 (demand 5 102) 12 = 171738 ∧ subtotal 5 (demand 5 102) 13 = 0 ∧ subtotal 5 (demand 5 102) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r15 : subtotal 5 (demand 5 102) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_2 (d : ℕ) := ([1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_2 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 102) d = data5_2 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_2r0
  · exact data5_2r1
  · exact data5_2r2
  · exact data5_2r3.1
  · exact data5_2r3.2.1
  · exact data5_2r3.2.2
  · exact data5_2r6.1
  · exact data5_2r6.2.1
  · exact data5_2r6.2.2.1
  · exact data5_2r6.2.2.2
  · exact data5_2r10.1
  · exact data5_2r10.2.1
  · exact data5_2r10.2.2.1
  · exact data5_2r10.2.2.2.1
  · exact data5_2r10.2.2.2.2
  · exact data5_2r15
private theorem calc5_2 : bill 5 102 = 11635408 := by
  rw [← fee_rows 5 102]
  refine Eq.trans (table 5 (demand 5 102) data5_2 test5_2) ?_
  decide +kernel
private theorem data5_3r0 : subtotal 5 (demand 5 98) 0 = 1588978 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r1 : subtotal 5 (demand 5 98) 1 = 1450195 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r2 : subtotal 5 (demand 5 98) 2 = 1312145 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r3 : subtotal 5 (demand 5 98) 3 = 1175060 ∧ subtotal 5 (demand 5 98) 4 = 1039292 ∧ subtotal 5 (demand 5 98) 5 = 905313 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r6 : subtotal 5 (demand 5 98) 6 = 777490 ∧ subtotal 5 (demand 5 98) 7 = 653077 ∧ subtotal 5 (demand 5 98) 8 = 536916 ∧ subtotal 5 (demand 5 98) 9 = 426317 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r10 : subtotal 5 (demand 5 98) 10 = 326627 ∧ subtotal 5 (demand 5 98) 11 = 235220 ∧ subtotal 5 (demand 5 98) 12 = 157986 ∧ subtotal 5 (demand 5 98) 13 = 0 ∧ subtotal 5 (demand 5 98) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r15 : subtotal 5 (demand 5 98) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_3 (d : ℕ) := ([1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_3 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 98) d = data5_3 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_3r0
  · exact data5_3r1
  · exact data5_3r2
  · exact data5_3r3.1
  · exact data5_3r3.2.1
  · exact data5_3r3.2.2
  · exact data5_3r6.1
  · exact data5_3r6.2.1
  · exact data5_3r6.2.2.1
  · exact data5_3r6.2.2.2
  · exact data5_3r10.1
  · exact data5_3r10.2.1
  · exact data5_3r10.2.2.1
  · exact data5_3r10.2.2.2.1
  · exact data5_3r10.2.2.2.2
  · exact data5_3r15
private theorem calc5_3 : bill 5 98 = 10584616 := by
  rw [← fee_rows 5 98]
  refine Eq.trans (table 5 (demand 5 98) data5_3 test5_3) ?_
  decide +kernel
private theorem data5_4r0 : subtotal 5 (demand 5 97) 0 = 1549140 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r1 : subtotal 5 (demand 5 97) 1 = 1414092 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r2 : subtotal 5 (demand 5 97) 2 = 1279760 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r3 : subtotal 5 (demand 5 97) 3 = 1146350 ∧ subtotal 5 (demand 5 97) 4 = 1014188 ∧ subtotal 5 (demand 5 97) 5 = 883720 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r6 : subtotal 5 (demand 5 97) 6 = 759202 ∧ subtotal 5 (demand 5 97) 7 = 637943 ∧ subtotal 5 (demand 5 97) 8 = 524671 ∧ subtotal 5 (demand 5 97) 9 = 416755 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r10 : subtotal 5 (demand 5 97) 10 = 319429 ∧ subtotal 5 (demand 5 97) 11 = 230132 ∧ subtotal 5 (demand 5 97) 12 = 154638 ∧ subtotal 5 (demand 5 97) 13 = 0 ∧ subtotal 5 (demand 5 97) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r15 : subtotal 5 (demand 5 97) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_4 (d : ℕ) := ([1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_4 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 97) d = data5_4 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_4r0
  · exact data5_4r1
  · exact data5_4r2
  · exact data5_4r3.1
  · exact data5_4r3.2.1
  · exact data5_4r3.2.2
  · exact data5_4r6.1
  · exact data5_4r6.2.1
  · exact data5_4r6.2.2.1
  · exact data5_4r6.2.2.2
  · exact data5_4r10.1
  · exact data5_4r10.2.1
  · exact data5_4r10.2.2.1
  · exact data5_4r10.2.2.2.1
  · exact data5_4r10.2.2.2.2
  · exact data5_4r15
private theorem calc5_4 : bill 5 97 = 10330020 := by
  rw [← fee_rows 5 97]
  refine Eq.trans (table 5 (demand 5 97) data5_4 test5_4) ?_
  decide +kernel
private theorem data5_5r0 : subtotal 5 (demand 5 93) 0 = 1395186 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r1 : subtotal 5 (demand 5 93) 1 = 1274480 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r2 : subtotal 5 (demand 5 93) 2 = 1154450 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r3 : subtotal 5 (demand 5 93) 3 = 1035198 ∧ subtotal 5 (demand 5 93) 4 = 916946 ∧ subtotal 5 (demand 5 93) 5 = 800036 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r6 : subtotal 5 (demand 5 93) 6 = 688290 ∧ subtotal 5 (demand 5 93) 7 = 579227 ∧ subtotal 5 (demand 5 93) 8 = 477131 ∧ subtotal 5 (demand 5 93) 9 = 379607 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r10 : subtotal 5 (demand 5 93) 10 = 291447 ∧ subtotal 5 (demand 5 93) 11 = 210340 ∧ subtotal 5 (demand 5 93) 12 = 141606 ∧ subtotal 5 (demand 5 93) 13 = 0 ∧ subtotal 5 (demand 5 93) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r15 : subtotal 5 (demand 5 93) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_5 (d : ℕ) := ([1395186,1274480,1154450,1035198,916946,800036,688290,579227,477131,379607,291447,210340,141606,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_5 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 93) d = data5_5 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_5r0
  · exact data5_5r1
  · exact data5_5r2
  · exact data5_5r3.1
  · exact data5_5r3.2.1
  · exact data5_5r3.2.2
  · exact data5_5r6.1
  · exact data5_5r6.2.1
  · exact data5_5r6.2.2.1
  · exact data5_5r6.2.2.2
  · exact data5_5r10.1
  · exact data5_5r10.2.1
  · exact data5_5r10.2.2.1
  · exact data5_5r10.2.2.2.1
  · exact data5_5r10.2.2.2.2
  · exact data5_5r15
private theorem calc5_5 : bill 5 93 = 9343944 := by
  rw [← fee_rows 5 93]
  refine Eq.trans (table 5 (demand 5 93) data5_5 test5_5) ?_
  decide +kernel
private theorem data5_6r0 : subtotal 5 (demand 5 92) 0 = 1358061 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r1 : subtotal 5 (demand 5 92) 1 = 1240789 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r2 : subtotal 5 (demand 5 92) 2 = 1124190 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r3 : subtotal 5 (demand 5 92) 3 = 1008340 ∧ subtotal 5 (demand 5 92) 4 = 893435 ∧ subtotal 5 (demand 5 92) 5 = 779791 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r6 : subtotal 5 (demand 5 92) 6 = 671124 ∧ subtotal 5 (demand 5 92) 7 = 565003 ∧ subtotal 5 (demand 5 92) 8 = 465606 ∧ subtotal 5 (demand 5 92) 9 = 370595 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r10 : subtotal 5 (demand 5 92) 10 = 284654 ∧ subtotal 5 (demand 5 92) 11 = 205532 ∧ subtotal 5 (demand 5 92) 12 = 138438 ∧ subtotal 5 (demand 5 92) 13 = 0 ∧ subtotal 5 (demand 5 92) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r15 : subtotal 5 (demand 5 92) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_6 (d : ℕ) := ([1358061,1240789,1124190,1008340,893435,779791,671124,565003,465606,370595,284654,205532,138438,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_6 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 92) d = data5_6 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_6r0
  · exact data5_6r1
  · exact data5_6r2
  · exact data5_6r3.1
  · exact data5_6r3.2.1
  · exact data5_6r3.2.2
  · exact data5_6r6.1
  · exact data5_6r6.2.1
  · exact data5_6r6.2.2.1
  · exact data5_6r6.2.2.2
  · exact data5_6r10.1
  · exact data5_6r10.2.1
  · exact data5_6r10.2.2.1
  · exact data5_6r10.2.2.2.1
  · exact data5_6r10.2.2.2.2
  · exact data5_6r15
private theorem calc5_6 : bill 5 92 = 9105558 := by
  rw [← fee_rows 5 92]
  refine Eq.trans (table 5 (demand 5 92) data5_6 test5_6) ?_
  decide +kernel
private theorem data5_7r0 : subtotal 5 (demand 5 88) 0 = 1215143 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r1 : subtotal 5 (demand 5 88) 1 = 1110970 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r2 : subtotal 5 (demand 5 88) 2 = 1007490 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r3 : subtotal 5 (demand 5 88) 3 = 904675 ∧ subtotal 5 (demand 5 88) 4 = 802617 ∧ subtotal 5 (demand 5 88) 5 = 701528 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r6 : subtotal 5 (demand 5 88) 6 = 604710 ∧ subtotal 5 (demand 5 88) 7 = 509927 ∧ subtotal 5 (demand 5 88) 8 = 420946 ∧ subtotal 5 (demand 5 88) 9 = 335647 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r10 : subtotal 5 (demand 5 88) 10 = 258292 ∧ subtotal 5 (demand 5 88) 11 = 186860 ∧ subtotal 5 (demand 5 88) 12 = 126126 ∧ subtotal 5 (demand 5 88) 13 = 0 ∧ subtotal 5 (demand 5 88) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r15 : subtotal 5 (demand 5 88) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_7 (d : ℕ) := ([1215143,1110970,1007490,904675,802617,701528,604710,509927,420946,335647,258292,186860,126126,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_7 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 88) d = data5_7 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_7r0
  · exact data5_7r1
  · exact data5_7r2
  · exact data5_7r3.1
  · exact data5_7r3.2.1
  · exact data5_7r3.2.2
  · exact data5_7r6.1
  · exact data5_7r6.2.1
  · exact data5_7r6.2.2.1
  · exact data5_7r6.2.2.2
  · exact data5_7r10.1
  · exact data5_7r10.2.1
  · exact data5_7r10.2.2.1
  · exact data5_7r10.2.2.2.1
  · exact data5_7r10.2.2.2.2
  · exact data5_7r15
private theorem calc5_7 : bill 5 88 = 8184931 := by
  rw [← fee_rows 5 88]
  refine Eq.trans (table 5 (demand 5 88) data5_7 test5_7) ?_
  decide +kernel
private theorem data5_8r0 : subtotal 5 (demand 5 87) 0 = 1180812 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r1 : subtotal 5 (demand 5 87) 1 = 1079754 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r2 : subtotal 5 (demand 5 87) 2 = 979402 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r3 : subtotal 5 (demand 5 87) 3 = 879702 ∧ subtotal 5 (demand 5 87) 4 = 780720 ∧ subtotal 5 (demand 5 87) 5 = 682642 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r6 : subtotal 5 (demand 5 87) 6 = 588669 ∧ subtotal 5 (demand 5 87) 7 = 496613 ∧ subtotal 5 (demand 5 87) 8 = 410141 ∧ subtotal 5 (demand 5 87) 9 = 327185 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r10 : subtotal 5 (demand 5 87) 10 = 251904 ∧ subtotal 5 (demand 5 87) 11 = 182332 ∧ subtotal 5 (demand 5 87) 12 = 123138 ∧ subtotal 5 (demand 5 87) 13 = 0 ∧ subtotal 5 (demand 5 87) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r15 : subtotal 5 (demand 5 87) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_8 (d : ℕ) := ([1180812,1079754,979402,879702,780720,682642,588669,496613,410141,327185,251904,182332,123138,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_8 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 87) d = data5_8 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_8r0
  · exact data5_8r1
  · exact data5_8r2
  · exact data5_8r3.1
  · exact data5_8r3.2.1
  · exact data5_8r3.2.2
  · exact data5_8r6.1
  · exact data5_8r6.2.1
  · exact data5_8r6.2.2.1
  · exact data5_8r6.2.2.2
  · exact data5_8r10.1
  · exact data5_8r10.2.1
  · exact data5_8r10.2.2.1
  · exact data5_8r10.2.2.2.1
  · exact data5_8r10.2.2.2.2
  · exact data5_8r15
private theorem calc5_8 : bill 5 87 = 7963014 := by
  rw [← fee_rows 5 87]
  refine Eq.trans (table 5 (demand 5 87) data5_8 test5_8) ?_
  decide +kernel
private theorem data5_9r0 : subtotal 5 (demand 5 83) 0 = 1049068 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r1 : subtotal 5 (demand 5 83) 1 = 959842 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r2 : subtotal 5 (demand 5 83) 2 = 871402 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r3 : subtotal 5 (demand 5 83) 3 = 783590 ∧ subtotal 5 (demand 5 83) 4 = 696368 ∧ subtotal 5 (demand 5 83) 5 = 609818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r6 : subtotal 5 (demand 5 83) 6 = 526755 ∧ subtotal 5 (demand 5 83) 7 = 445177 ∧ subtotal 5 (demand 5 83) 8 = 368361 ∧ subtotal 5 (demand 5 83) 9 = 294437 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r10 : subtotal 5 (demand 5 83) 10 = 227162 ∧ subtotal 5 (demand 5 83) 11 = 164780 ∧ subtotal 5 (demand 5 83) 12 = 111546 ∧ subtotal 5 (demand 5 83) 13 = 0 ∧ subtotal 5 (demand 5 83) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r15 : subtotal 5 (demand 5 83) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_9 (d : ℕ) := ([1049068,959842,871402,783590,696368,609818,526755,445177,368361,294437,227162,164780,111546,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_9 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 83) d = data5_9 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_9r0
  · exact data5_9r1
  · exact data5_9r2
  · exact data5_9r3.1
  · exact data5_9r3.2.1
  · exact data5_9r3.2.2
  · exact data5_9r6.1
  · exact data5_9r6.2.1
  · exact data5_9r6.2.2.1
  · exact data5_9r6.2.2.2
  · exact data5_9r10.1
  · exact data5_9r10.2.1
  · exact data5_9r10.2.2.1
  · exact data5_9r10.2.2.2.1
  · exact data5_9r10.2.2.2.2
  · exact data5_9r15
private theorem calc5_9 : bill 5 83 = 7108306 := by
  rw [← fee_rows 5 83]
  refine Eq.trans (table 5 (demand 5 83) data5_9 test5_9) ?_
  decide +kernel
private theorem data5_10r0 : subtotal 5 (demand 5 82) 0 = 1017536 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r1 : subtotal 5 (demand 5 82) 1 = 931109 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r2 : subtotal 5 (demand 5 82) 2 = 845495 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r3 : subtotal 5 (demand 5 82) 3 = 760510 ∧ subtotal 5 (demand 5 82) 4 = 676090 ∧ subtotal 5 (demand 5 82) 5 = 592292 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r6 : subtotal 5 (demand 5 82) 6 = 511839 ∧ subtotal 5 (demand 5 82) 7 = 432773 ∧ subtotal 5 (demand 5 82) 8 = 358276 ∧ subtotal 5 (demand 5 82) 9 = 286525 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r10 : subtotal 5 (demand 5 82) 10 = 221179 ∧ subtotal 5 (demand 5 82) 11 = 160532 ∧ subtotal 5 (demand 5 82) 12 = 108738 ∧ subtotal 5 (demand 5 82) 13 = 0 ∧ subtotal 5 (demand 5 82) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r15 : subtotal 5 (demand 5 82) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_10 (d : ℕ) := ([1017536,931109,845495,760510,676090,592292,511839,432773,358276,286525,221179,160532,108738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_10 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 82) d = data5_10 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_10r0
  · exact data5_10r1
  · exact data5_10r2
  · exact data5_10r3.1
  · exact data5_10r3.2.1
  · exact data5_10r3.2.2
  · exact data5_10r6.1
  · exact data5_10r6.2.1
  · exact data5_10r6.2.2.1
  · exact data5_10r6.2.2.2
  · exact data5_10r10.1
  · exact data5_10r10.2.1
  · exact data5_10r10.2.2.1
  · exact data5_10r10.2.2.2.1
  · exact data5_10r10.2.2.2.2
  · exact data5_10r15
private theorem calc5_10 : bill 5 82 = 6902894 := by
  rw [← fee_rows 5 82]
  refine Eq.trans (table 5 (demand 5 82) data5_10 test5_10) ?_
  decide +kernel
private theorem data5_11r0 : subtotal 5 (demand 5 78) 0 = 897083 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r1 : subtotal 5 (demand 5 78) 1 = 821195 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r2 : subtotal 5 (demand 5 78) 2 = 746260 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r3 : subtotal 5 (demand 5 78) 3 = 671990 ∧ subtotal 5 (demand 5 78) 4 = 598218 ∧ subtotal 5 (demand 5 78) 5 = 524908 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r6 : subtotal 5 (demand 5 78) 6 = 454425 ∧ subtotal 5 (demand 5 78) 7 = 384977 ∧ subtotal 5 (demand 5 78) 8 = 319376 ∧ subtotal 5 (demand 5 78) 9 = 255977 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r10 : subtotal 5 (demand 5 78) 10 = 198057 ∧ subtotal 5 (demand 5 78) 11 = 144100 ∧ subtotal 5 (demand 5 78) 12 = 97866 ∧ subtotal 5 (demand 5 78) 13 = 0 ∧ subtotal 5 (demand 5 78) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r15 : subtotal 5 (demand 5 78) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_11 (d : ℕ) := ([897083,821195,746260,671990,598218,524908,454425,384977,319376,255977,198057,144100,97866,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_11 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 78) d = data5_11 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_11r0
  · exact data5_11r1
  · exact data5_11r2
  · exact data5_11r3.1
  · exact data5_11r3.2.1
  · exact data5_11r3.2.2
  · exact data5_11r6.1
  · exact data5_11r6.2.1
  · exact data5_11r6.2.2.1
  · exact data5_11r6.2.2.2
  · exact data5_11r10.1
  · exact data5_11r10.2.1
  · exact data5_11r10.2.2.1
  · exact data5_11r10.2.2.2.1
  · exact data5_11r10.2.2.2.2
  · exact data5_11r15
private theorem calc5_11 : bill 5 78 = 6114432 := by
  rw [← fee_rows 5 78]
  refine Eq.trans (table 5 (demand 5 78) data5_11 test5_11) ?_
  decide +kernel
theorem layer5 : size 5 = 2766218316030 ∧ total 5 = 10526281 := by
  refine ⟨calc5_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc5_1,calc5_2,calc5_3,calc5_4,calc5_5,calc5_6,calc5_7,calc5_8,calc5_9,calc5_10,calc5_11]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
