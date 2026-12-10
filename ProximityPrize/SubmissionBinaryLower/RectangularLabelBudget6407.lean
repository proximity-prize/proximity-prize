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

abbrev W : ℕ := 160738967
abbrev seed (q : ℕ) : ℕ := 6000000*q

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private theorem source0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (0+i))=32775416028 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source1 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (6+i))=30774736836 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source2 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (12+i))=28774057644 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source3 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (18+i))=26773378452 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source4 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (24+i))=24772699260 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source5 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (30+i))=22772020068 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source6 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (36+i))=20771340876 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source7 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (42+i))=18770661684 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source8 : (∑ i∈Finset.range 1, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) (48+i))=1480860174 := by norm_num [Finset.sum_range_succ,fastParity]

private theorem source_dimension : rectCount 1048575 160738967 48 105=207665171022 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=32775416028 := by simpa only [zero_add] using source0
  have p1 : (∑ i∈Finset.range 12, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=63550152864 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) 6 6 32775416028 30774736836 p0 source1
  have p2 : (∑ i∈Finset.range 18, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=92324210508 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) 12 6 63550152864 28774057644 p1 source2
  have p3 : (∑ i∈Finset.range 24, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=119097588960 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) 18 6 92324210508 26773378452 p2 source3
  have p4 : (∑ i∈Finset.range 30, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=143870288220 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) 24 6 119097588960 24772699260 p3 source4
  have p5 : (∑ i∈Finset.range 36, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=166642308288 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) 30 6 143870288220 22772020068 p4 source5
  have p6 : (∑ i∈Finset.range 42, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=187413649164 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) 36 6 166642308288 20771340876 p5 source6
  have p7 : (∑ i∈Finset.range 48, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=206184310848 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) 42 6 187413649164 18770661684 p6 source7
  have p8 : (∑ i∈Finset.range 49, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) i)=207665171022 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160738967 48 105 k r) 48 1 206184310848 1480860174 p7 source8
  exact p8

private theorem cofactor0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) (0+i))=30495807918 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor1 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) (6+i))=28570626054 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor2 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) (12+i))=26645444190 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor3 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) (18+i))=24720262326 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor4 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) (24+i))=22795080462 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor5 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) (30+i))=20869898598 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor6 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) (36+i))=18944716734 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor7 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) (42+i))=15681456234 := by norm_num [Finset.sum_range_succ,fastParity]

private theorem cofactor_dimension : rectCount 1048575 155233974 47 101=188723292516 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) i)=30495807918 := by simpa only [zero_add] using cofactor0
  have p1 : (∑ i∈Finset.range 12, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) i)=59066433972 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) 6 6 30495807918 28570626054 p0 cofactor1
  have p2 : (∑ i∈Finset.range 18, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) i)=85711878162 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) 12 6 59066433972 26645444190 p1 cofactor2
  have p3 : (∑ i∈Finset.range 24, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) i)=110432140488 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) 18 6 85711878162 24720262326 p2 cofactor3
  have p4 : (∑ i∈Finset.range 30, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) i)=133227220950 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) 24 6 110432140488 22795080462 p3 cofactor4
  have p5 : (∑ i∈Finset.range 36, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) i)=154097119548 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) 30 6 133227220950 20869898598 p4 cofactor5
  have p6 : (∑ i∈Finset.range 42, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) i)=173041836282 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) 36 6 154097119548 18944716734 p5 cofactor6
  have p7 : (∑ i∈Finset.range 48, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) i)=188723292516 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155233974 47 101 k r) 42 6 173041836282 15681456234 p6 cofactor7
  exact p7

private theorem rank1 : rankKerD 48 48=76048 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem rank2 : rankKerD 46 47=68103 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem arithmetic (q H : ℕ) (hq : q=1 ∨ q=2) (hh : H≤106*q) :
    2097152*(76048*(seed q+1)+1080*(seed q+48*H+1))+188723292516*(seed q+1) <
      207665171022*(seed q+1-q*153)+2097152*(68103*(seed q-H+1-q*139)) := by
  rcases hq with rfl|rfl <;> norm_num [seed] at hh ⊢ <;> omega

attribute [local irreducible] rectCount rankKerD

theorem numeric_surplus (q WF H : ℕ) (hq : q=1 ∨ q=2) (lo : 5504993≤WF) (hh : H≤106*q) :
    2097152*(rankKerD 48 48*(seed q+1)+1080*(seed q+48*H+1))+
      rectCount 1048575 (W-WF) 47 101*(seed q+1) <
      rectCount 1048575 W 48 105*(seed q+1-q*153)+2097152*(rankKerD 46 47*(seed q-H+1-q*139)) := by
  have c : rectCount 1048575 (W-WF) 47 101≤188723292516 :=
    (rect_mono 1048575 (W-WF) 155233974 47 101 (by decide)
      (show W-WF≤155233974 by change 160738967-WF≤155233974; omega)).trans_eq cofactor_dimension
  have src : rectCount 1048575 W 48 105=207665171022 := source_dimension
  rw [rank1,rank2,src]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _).trans_lt (arithmetic q H hq hh)

end ProximityPrize.SubmissionBinaryLower.B6407RectangularLabelBudget
