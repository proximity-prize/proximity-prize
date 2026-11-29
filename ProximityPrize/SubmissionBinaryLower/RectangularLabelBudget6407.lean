import ProximityPrize.SubmissionBinaryLower.RectangularScalarBudget6407
import ProximityPrize.SubmissionBinaryLower.RectangularOrdinateGraded6407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularLabelBudget

open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402RegularSystem
open B6407RectangularOrdinate B6407RectangularOrdinateCount B6407RectangularOrdinateGraded
open B6407RectangularScalarBudget (fastParity parity_eq transfer_surplus)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

abbrev W : ℕ := 160749593
abbrev seed (q : ℕ) : ℕ := 5000000*q

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private theorem source0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (0+i))=32778795096 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source1 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (6+i))=30778115904 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source2 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (12+i))=28777436712 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source3 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (18+i))=26776757520 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source4 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (24+i))=24776078328 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source5 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (30+i))=22775399136 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source6 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (36+i))=20774719944 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source7 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (42+i))=18774040752 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source8 : (∑ i∈Finset.range 1, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) (48+i))=1481141763 := by norm_num [Finset.sum_range_succ,fastParity]

private theorem source_dimension : rectCount 1048575 160749593 48 105=207692485155 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=32778795096 := by simpa only [zero_add] using source0
  have p1 : (∑ i∈Finset.range 12, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=63556911000 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) 6 6 32778795096 30778115904 p0 source1
  have p2 : (∑ i∈Finset.range 18, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=92334347712 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) 12 6 63556911000 28777436712 p1 source2
  have p3 : (∑ i∈Finset.range 24, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=119111105232 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) 18 6 92334347712 26776757520 p2 source3
  have p4 : (∑ i∈Finset.range 30, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=143887183560 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) 24 6 119111105232 24776078328 p3 source4
  have p5 : (∑ i∈Finset.range 36, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=166662582696 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) 30 6 143887183560 22775399136 p4 source5
  have p6 : (∑ i∈Finset.range 42, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=187437302640 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) 36 6 166662582696 20774719944 p5 source6
  have p7 : (∑ i∈Finset.range 48, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=206211343392 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) 42 6 187437302640 18774040752 p6 source7
  have p8 : (∑ i∈Finset.range 49, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) i)=207692485155 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160749593 48 105 k r) 48 1 206211343392 1481141763 p7 source8
  exact p8

private theorem cofactor0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) (0+i))=30499059474 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor1 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) (6+i))=28573877610 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor2 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) (12+i))=26648695746 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor3 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) (18+i))=24723513882 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor4 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) (24+i))=22798332018 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor5 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) (30+i))=20873150154 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor6 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) (36+i))=18947968290 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor7 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) (42+i))=15684436827 := by norm_num [Finset.sum_range_succ,fastParity]

private theorem cofactor_dimension : rectCount 1048575 155244600 47 101=188749034001 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) i)=30499059474 := by simpa only [zero_add] using cofactor0
  have p1 : (∑ i∈Finset.range 12, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) i)=59072937084 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) 6 6 30499059474 28573877610 p0 cofactor1
  have p2 : (∑ i∈Finset.range 18, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) i)=85721632830 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) 12 6 59072937084 26648695746 p1 cofactor2
  have p3 : (∑ i∈Finset.range 24, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) i)=110445146712 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) 18 6 85721632830 24723513882 p2 cofactor3
  have p4 : (∑ i∈Finset.range 30, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) i)=133243478730 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) 24 6 110445146712 22798332018 p3 cofactor4
  have p5 : (∑ i∈Finset.range 36, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) i)=154116628884 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) 30 6 133243478730 20873150154 p4 cofactor5
  have p6 : (∑ i∈Finset.range 42, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) i)=173064597174 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) 36 6 154116628884 18947968290 p5 cofactor6
  have p7 : (∑ i∈Finset.range 48, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) i)=188749034001 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155244600 47 101 k r) 42 6 173064597174 15684436827 p6 cofactor7
  exact p7


private theorem rank1 : rankKerD 48 48=76048 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem rank2 : rankKerD 46 47=68103 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem arithmetic (q H : ℕ) (hq : q=1 ∨ q=2) (hh : H≤106*q) :
    2097152*(76048*(seed q+1)+1080*(seed q+48*H+1))+188749034001*(seed q+1) <
      207692485155*(seed q+1-q*153)+2097152*(68103*(seed q-H+1-q*139)) := by
  rcases hq with rfl|rfl <;> norm_num [seed] at hh ⊢ <;> omega

attribute [local irreducible] rectCount rankKerD



theorem numeric_surplus (q WF H : ℕ) (hq : q=1 ∨ q=2) (lo : 5504993≤WF) (hh : H≤106*q) :
    2097152*(rankKerD 48 48*(seed q+1)+1080*(seed q+48*H+1))+
      rectCount 1048575 (W-WF) 47 101*(seed q+1) <
      rectCount 1048575 W 48 105*(seed q+1-q*153)+2097152*(rankKerD 46 47*(seed q-H+1-q*139)) := by
  have c : rectCount 1048575 (W-WF) 47 101≤188749034001 :=
    (rect_mono 1048575 (W-WF) 155244600 47 101 (by decide)
      (show W-WF≤155244600 by change 160749593-WF≤155244600; omega)).trans_eq cofactor_dimension
  have src : rectCount 1048575 W 48 105=207692485155 := source_dimension
  rw [rank1,rank2,src]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _).trans_lt (arithmetic q H hq hh)

end ProximityPrize.SubmissionBinaryLower.B6407RectangularLabelBudget
