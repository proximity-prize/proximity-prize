import ProximityPrize.SubmissionLower.QuinticFast

set_option linter.all false
set_option Elab.async false

section UnitQuinticRow0
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data0_0r0 : subtotal 0 (capacity 0) 0 = 752215903992 := by decide +kernel
private theorem data0_0r1 : subtotal 0 (capacity 0) 1 = 689995751016 := by decide +kernel
private theorem data0_0r2 : subtotal 0 (capacity 0) 2 = 629767172688 := by decide +kernel
private theorem data0_0r3 : subtotal 0 (capacity 0) 3 = 571607378520 ∧ subtotal 0 (capacity 0) 4 = 515593578024 ∧ subtotal 0 (capacity 0) 5 = 461802980712 := by decide +kernel
private theorem data0_0r6 : subtotal 0 (capacity 0) 6 = 410312796096 ∧ subtotal 0 (capacity 0) 7 = 361200233688 ∧ subtotal 0 (capacity 0) 8 = 314542503000 ∧ subtotal 0 (capacity 0) 9 = 270416813544 := by decide +kernel
private theorem data0_0r10 : subtotal 0 (capacity 0) 10 = 228900374832 ∧ subtotal 0 (capacity 0) 11 = 190916464440 ∧ subtotal 0 (capacity 0) 12 = 155711241984 ∧ subtotal 0 (capacity 0) 13 = 124223135328 ∧ subtotal 0 (capacity 0) 14 = 95683550160 := by decide +kernel
private theorem data0_0r15 : subtotal 0 (capacity 0) 15 = 71046502920 ∧ subtotal 0 (capacity 0) 16 = 49530446784 ∧ subtotal 0 (capacity 0) 17 = 32108554008 ∧ subtotal 0 (capacity 0) 18 = 0 ∧ subtotal 0 (capacity 0) 19 = 0 ∧ subtotal 0 (capacity 0) 20 = 0 := by decide +kernel
private def data0_0 (d : ℕ) := ([752215903992,689995751016,629767172688,571607378520,515593578024,461802980712,410312796096,361200233688,314542503000,270416813544,228900374832,190916464440,155711241984,124223135328,95683550160,71046502920,49530446784,32108554008,0,0,0] : List ℕ)[d]?.getD 0
private theorem test0_0 (d : ℕ) (hd : d<wt 0/3+1) : subtotal 0 (capacity 0) d = data0_0 d := by
  change d < 21 at hd
  interval_cases d
  · exact data0_0r0
  · exact data0_0r1
  · exact data0_0r2
  · exact data0_0r3.1
  · exact data0_0r3.2.1
  · exact data0_0r3.2.2
  · exact data0_0r6.1
  · exact data0_0r6.2.1
  · exact data0_0r6.2.2.1
  · exact data0_0r6.2.2.2
  · exact data0_0r10.1
  · exact data0_0r10.2.1
  · exact data0_0r10.2.2.1
  · exact data0_0r10.2.2.2.1
  · exact data0_0r10.2.2.2.2
  · exact data0_0r15.1
  · exact data0_0r15.2.1
  · exact data0_0r15.2.2.1
  · exact data0_0r15.2.2.2.1
  · exact data0_0r15.2.2.2.2.1
  · exact data0_0r15.2.2.2.2.2
private theorem calc0_0 : size 0 = 5925575381736 := by
  rw [← col_rows 0]
  refine Eq.trans (table 0 (capacity 0) data0_0 test0_0) ?_
  decide +kernel
private theorem data0_1r0 : subtotal 0 (demand 0 102) 0 = 2534631 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r1 : subtotal 0 (demand 0 102) 1 = 2376964 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r2 : subtotal 0 (demand 0 102) 2 = 2220250 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r3 : subtotal 0 (demand 0 102) 3 = 2064225 ∧ subtotal 0 (demand 0 102) 4 = 1908745 ∧ subtotal 0 (demand 0 102) 5 = 1753786 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r6 : subtotal 0 (demand 0 102) 6 = 1599444 ∧ subtotal 0 (demand 0 102) 7 = 1445935 ∧ subtotal 0 (demand 0 102) 8 = 1293595 ∧ subtotal 0 (demand 0 102) 9 = 1142880 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r10 : subtotal 0 (demand 0 102) 10 = 994366 ∧ subtotal 0 (demand 0 102) 11 = 852874 ∧ subtotal 0 (demand 0 102) 12 = 715428 ∧ subtotal 0 (demand 0 102) 13 = 587336 ∧ subtotal 0 (demand 0 102) 14 = 465665 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r15 : subtotal 0 (demand 0 102) 15 = 356229 ∧ subtotal 0 (demand 0 102) 16 = 256132 ∧ subtotal 0 (demand 0 102) 17 = 171738 ∧ subtotal 0 (demand 0 102) 18 = 0 ∧ subtotal 0 (demand 0 102) 19 = 0 ∧ subtotal 0 (demand 0 102) 20 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data0_1 (d : ℕ) := ([2534631,2376964,2220250,2064225,1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test0_1 (d : ℕ) (hd : d<wt 0/3+1) : subtotal 0 (demand 0 102) d = data0_1 d := by
  change d < 21 at hd
  interval_cases d
  · exact data0_1r0
  · exact data0_1r1
  · exact data0_1r2
  · exact data0_1r3.1
  · exact data0_1r3.2.1
  · exact data0_1r3.2.2
  · exact data0_1r6.1
  · exact data0_1r6.2.1
  · exact data0_1r6.2.2.1
  · exact data0_1r6.2.2.2
  · exact data0_1r10.1
  · exact data0_1r10.2.1
  · exact data0_1r10.2.2.1
  · exact data0_1r10.2.2.2.1
  · exact data0_1r10.2.2.2.2
  · exact data0_1r15.1
  · exact data0_1r15.2.1
  · exact data0_1r15.2.2.1
  · exact data0_1r15.2.2.2.1
  · exact data0_1r15.2.2.2.2.1
  · exact data0_1r15.2.2.2.2.2
private theorem calc0_1 : bill 0 102 = 22740223 := by
  rw [← fee_rows 0 102]
  refine Eq.trans (table 0 (demand 0 102) data0_1 test0_1) ?_
  decide +kernel
theorem layer0 : size 0 = 5925575381736 ∧ total 0 = 22740223 := by
  refine ⟨calc0_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc0_1]
  <;> decide +kernel
end
end Aster71.Contact.JointSeed.Quintic
end
end UnitQuinticRow0

section UnitQuinticRow1
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data1_0r0 : subtotal 1 (capacity 1) 0 = 689995751016 := by decide +kernel
private theorem data1_0r1 : subtotal 1 (capacity 1) 1 = 629767172688 := by decide +kernel
private theorem data1_0r2 : subtotal 1 (capacity 1) 2 = 571607378520 := by decide +kernel
private theorem data1_0r3 : subtotal 1 (capacity 1) 3 = 515593578024 ∧ subtotal 1 (capacity 1) 4 = 461802980712 ∧ subtotal 1 (capacity 1) 5 = 410312796096 := by decide +kernel
private theorem data1_0r6 : subtotal 1 (capacity 1) 6 = 361200233688 ∧ subtotal 1 (capacity 1) 7 = 314542503000 ∧ subtotal 1 (capacity 1) 8 = 270416813544 ∧ subtotal 1 (capacity 1) 9 = 228900374832 := by decide +kernel
private theorem data1_0r10 : subtotal 1 (capacity 1) 10 = 190916464440 ∧ subtotal 1 (capacity 1) 11 = 155711241984 ∧ subtotal 1 (capacity 1) 12 = 124223135328 ∧ subtotal 1 (capacity 1) 13 = 95683550160 ∧ subtotal 1 (capacity 1) 14 = 71046502920 := by decide +kernel
private theorem data1_0r15 : subtotal 1 (capacity 1) 15 = 49530446784 ∧ subtotal 1 (capacity 1) 16 = 32108554008 ∧ subtotal 1 (capacity 1) 17 = 0 ∧ subtotal 1 (capacity 1) 18 = 0 ∧ subtotal 1 (capacity 1) 19 = 0 := by decide +kernel
private def data1_0 (d : ℕ) := ([689995751016,629767172688,571607378520,515593578024,461802980712,410312796096,361200233688,314542503000,270416813544,228900374832,190916464440,155711241984,124223135328,95683550160,71046502920,49530446784,32108554008,0,0,0] : List ℕ)[d]?.getD 0
private theorem test1_0 (d : ℕ) (hd : d<wt 1/3+1) : subtotal 1 (capacity 1) d = data1_0 d := by
  change d < 20 at hd
  interval_cases d
  · exact data1_0r0
  · exact data1_0r1
  · exact data1_0r2
  · exact data1_0r3.1
  · exact data1_0r3.2.1
  · exact data1_0r3.2.2
  · exact data1_0r6.1
  · exact data1_0r6.2.1
  · exact data1_0r6.2.2.1
  · exact data1_0r6.2.2.2
  · exact data1_0r10.1
  · exact data1_0r10.2.1
  · exact data1_0r10.2.2.1
  · exact data1_0r10.2.2.2.1
  · exact data1_0r10.2.2.2.2
  · exact data1_0r15.1
  · exact data1_0r15.2.1
  · exact data1_0r15.2.2.1
  · exact data1_0r15.2.2.2.1
  · exact data1_0r15.2.2.2.2
private theorem calc1_0 : size 1 = 5173359477744 := by
  rw [← col_rows 1]
  refine Eq.trans (table 1 (capacity 1) data1_0 test1_0) ?_
  decide +kernel
private theorem data1_1r0 : subtotal 1 (demand 1 97) 0 = 2096572 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r1 : subtotal 1 (demand 1 97) 1 = 1958320 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r2 : subtotal 1 (demand 1 97) 2 = 1821160 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r3 : subtotal 1 (demand 1 97) 3 = 1684818 ∧ subtotal 1 (demand 1 97) 4 = 1549140 ∧ subtotal 1 (demand 1 97) 5 = 1414092 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r6 : subtotal 1 (demand 1 97) 6 = 1279760 ∧ subtotal 1 (demand 1 97) 7 = 1146350 ∧ subtotal 1 (demand 1 97) 8 = 1014188 ∧ subtotal 1 (demand 1 97) 9 = 883720 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r10 : subtotal 1 (demand 1 97) 10 = 759202 ∧ subtotal 1 (demand 1 97) 11 = 637943 ∧ subtotal 1 (demand 1 97) 12 = 524671 ∧ subtotal 1 (demand 1 97) 13 = 416755 ∧ subtotal 1 (demand 1 97) 14 = 319429 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r15 : subtotal 1 (demand 1 97) 15 = 230132 ∧ subtotal 1 (demand 1 97) 16 = 154638 ∧ subtotal 1 (demand 1 97) 17 = 0 ∧ subtotal 1 (demand 1 97) 18 = 0 ∧ subtotal 1 (demand 1 97) 19 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data1_1 (d : ℕ) := ([2096572,1958320,1821160,1684818,1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test1_1 (d : ℕ) (hd : d<wt 1/3+1) : subtotal 1 (demand 1 97) d = data1_1 d := by
  change d < 20 at hd
  interval_cases d
  · exact data1_1r0
  · exact data1_1r1
  · exact data1_1r2
  · exact data1_1r3.1
  · exact data1_1r3.2.1
  · exact data1_1r3.2.2
  · exact data1_1r6.1
  · exact data1_1r6.2.1
  · exact data1_1r6.2.2.1
  · exact data1_1r6.2.2.2
  · exact data1_1r10.1
  · exact data1_1r10.2.1
  · exact data1_1r10.2.2.1
  · exact data1_1r10.2.2.2.1
  · exact data1_1r10.2.2.2.2
  · exact data1_1r15.1
  · exact data1_1r15.2.1
  · exact data1_1r15.2.2.1
  · exact data1_1r15.2.2.2.1
  · exact data1_1r15.2.2.2.2
private theorem calc1_1 : bill 1 97 = 17890890 := by
  rw [← fee_rows 1 97]
  refine Eq.trans (table 1 (demand 1 97) data1_1 test1_1) ?_
  decide +kernel
private theorem data1_2r0 : subtotal 1 (demand 1 102) 0 = 2376964 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r1 : subtotal 1 (demand 1 102) 1 = 2220250 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r2 : subtotal 1 (demand 1 102) 2 = 2064225 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r3 : subtotal 1 (demand 1 102) 3 = 1908745 ∧ subtotal 1 (demand 1 102) 4 = 1753786 ∧ subtotal 1 (demand 1 102) 5 = 1599444 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r6 : subtotal 1 (demand 1 102) 6 = 1445935 ∧ subtotal 1 (demand 1 102) 7 = 1293595 ∧ subtotal 1 (demand 1 102) 8 = 1142880 ∧ subtotal 1 (demand 1 102) 9 = 994366 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r10 : subtotal 1 (demand 1 102) 10 = 852874 ∧ subtotal 1 (demand 1 102) 11 = 715428 ∧ subtotal 1 (demand 1 102) 12 = 587336 ∧ subtotal 1 (demand 1 102) 13 = 465665 ∧ subtotal 1 (demand 1 102) 14 = 356229 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r15 : subtotal 1 (demand 1 102) 15 = 256132 ∧ subtotal 1 (demand 1 102) 16 = 171738 ∧ subtotal 1 (demand 1 102) 17 = 0 ∧ subtotal 1 (demand 1 102) 18 = 0 ∧ subtotal 1 (demand 1 102) 19 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data1_2 (d : ℕ) := ([2376964,2220250,2064225,1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test1_2 (d : ℕ) (hd : d<wt 1/3+1) : subtotal 1 (demand 1 102) d = data1_2 d := by
  change d < 20 at hd
  interval_cases d
  · exact data1_2r0
  · exact data1_2r1
  · exact data1_2r2
  · exact data1_2r3.1
  · exact data1_2r3.2.1
  · exact data1_2r3.2.2
  · exact data1_2r6.1
  · exact data1_2r6.2.1
  · exact data1_2r6.2.2.1
  · exact data1_2r6.2.2.2
  · exact data1_2r10.1
  · exact data1_2r10.2.1
  · exact data1_2r10.2.2.1
  · exact data1_2r10.2.2.2.1
  · exact data1_2r10.2.2.2.2
  · exact data1_2r15.1
  · exact data1_2r15.2.1
  · exact data1_2r15.2.2.1
  · exact data1_2r15.2.2.2.1
  · exact data1_2r15.2.2.2.2
private theorem calc1_2 : bill 1 102 = 20205592 := by
  rw [← fee_rows 1 102]
  refine Eq.trans (table 1 (demand 1 102) data1_2 test1_2) ?_
  decide +kernel
private theorem data1_3r0 : subtotal 1 (demand 1 98) 0 = 2151000 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r1 : subtotal 1 (demand 1 98) 1 = 2009205 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r2 : subtotal 1 (demand 1 98) 2 = 1868415 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r3 : subtotal 1 (demand 1 98) 3 = 1728382 ∧ subtotal 1 (demand 1 98) 4 = 1588978 ∧ subtotal 1 (demand 1 98) 5 = 1450195 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r6 : subtotal 1 (demand 1 98) 6 = 1312145 ∧ subtotal 1 (demand 1 98) 7 = 1175060 ∧ subtotal 1 (demand 1 98) 8 = 1039292 ∧ subtotal 1 (demand 1 98) 9 = 905313 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r10 : subtotal 1 (demand 1 98) 10 = 777490 ∧ subtotal 1 (demand 1 98) 11 = 653077 ∧ subtotal 1 (demand 1 98) 12 = 536916 ∧ subtotal 1 (demand 1 98) 13 = 426317 ∧ subtotal 1 (demand 1 98) 14 = 326627 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r15 : subtotal 1 (demand 1 98) 15 = 235220 ∧ subtotal 1 (demand 1 98) 16 = 157986 ∧ subtotal 1 (demand 1 98) 17 = 0 ∧ subtotal 1 (demand 1 98) 18 = 0 ∧ subtotal 1 (demand 1 98) 19 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data1_3 (d : ℕ) := ([2151000,2009205,1868415,1728382,1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test1_3 (d : ℕ) (hd : d<wt 1/3+1) : subtotal 1 (demand 1 98) d = data1_3 d := by
  change d < 20 at hd
  interval_cases d
  · exact data1_3r0
  · exact data1_3r1
  · exact data1_3r2
  · exact data1_3r3.1
  · exact data1_3r3.2.1
  · exact data1_3r3.2.2
  · exact data1_3r6.1
  · exact data1_3r6.2.1
  · exact data1_3r6.2.2.1
  · exact data1_3r6.2.2.2
  · exact data1_3r10.1
  · exact data1_3r10.2.1
  · exact data1_3r10.2.2.1
  · exact data1_3r10.2.2.2.1
  · exact data1_3r10.2.2.2.2
  · exact data1_3r15.1
  · exact data1_3r15.2.1
  · exact data1_3r15.2.2.1
  · exact data1_3r15.2.2.2.1
  · exact data1_3r15.2.2.2.2
private theorem calc1_3 : bill 1 98 = 18341618 := by
  rw [← fee_rows 1 98]
  refine Eq.trans (table 1 (demand 1 98) data1_3 test1_3) ?_
  decide +kernel
theorem layer1 : size 1 = 5173359477744 ∧ total 1 = 19754864 := by
  refine ⟨calc1_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc1_1,calc1_2,calc1_3]
  <;> decide +kernel
end
end Aster71.Contact.JointSeed.Quintic
end
end UnitQuinticRow1
