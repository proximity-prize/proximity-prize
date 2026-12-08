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

abbrev W : ℕ := 160744313
abbrev seed (q : ℕ) : ℕ := 5000000*q

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private theorem source0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (0+i))=32777116056 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source1 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (6+i))=30776436864 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source2 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (12+i))=28775757672 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source3 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (18+i))=26775078480 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source4 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (24+i))=24774399288 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source5 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (30+i))=22773720096 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source6 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (36+i))=20773040904 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source7 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (42+i))=18772361712 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source8 : (∑ i∈Finset.range 1, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) (48+i))=1481001843 := by norm_num [Finset.sum_range_succ,fastParity]

private theorem source_dimension : rectCount 1048575 160744313 48 105=207678912915 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=32777116056 := by simpa only [zero_add] using source0
  have p1 : (∑ i∈Finset.range 12, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=63553552920 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) 6 6 32777116056 30776436864 p0 source1
  have p2 : (∑ i∈Finset.range 18, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=92329310592 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) 12 6 63553552920 28775757672 p1 source2
  have p3 : (∑ i∈Finset.range 24, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=119104389072 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) 18 6 92329310592 26775078480 p2 source3
  have p4 : (∑ i∈Finset.range 30, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=143878788360 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) 24 6 119104389072 24774399288 p3 source4
  have p5 : (∑ i∈Finset.range 36, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=166652508456 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) 30 6 143878788360 22773720096 p4 source5
  have p6 : (∑ i∈Finset.range 42, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=187425549360 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) 36 6 166652508456 20773040904 p5 source6
  have p7 : (∑ i∈Finset.range 48, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=206197911072 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) 42 6 187425549360 18772361712 p6 source7
  have p8 : (∑ i∈Finset.range 49, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) i)=207678912915 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 160744313 48 105 k r) 48 1 206197911072 1481001843 p7 source8
  exact p8

private theorem cofactor0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) (0+i))=30497443794 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor1 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) (6+i))=28572261930 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor2 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) (12+i))=26647080066 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor3 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) (18+i))=24721898202 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor4 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) (24+i))=22796716338 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor5 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) (30+i))=20871534474 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor6 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) (36+i))=18946352610 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor7 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) (42+i))=15682955787 := by norm_num [Finset.sum_range_succ,fastParity]

private theorem cofactor_dimension : rectCount 1048575 155239320 47 101=188736243201 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ i∈Finset.range 6, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) i)=30497443794 := by simpa only [zero_add] using cofactor0
  have p1 : (∑ i∈Finset.range 12, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) i)=59069705724 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) 6 6 30497443794 28572261930 p0 cofactor1
  have p2 : (∑ i∈Finset.range 18, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) i)=85716785790 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) 12 6 59069705724 26647080066 p1 cofactor2
  have p3 : (∑ i∈Finset.range 24, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) i)=110438683992 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) 18 6 85716785790 24721898202 p2 cofactor3
  have p4 : (∑ i∈Finset.range 30, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) i)=133235400330 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) 24 6 110438683992 22796716338 p3 cofactor4
  have p5 : (∑ i∈Finset.range 36, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) i)=154106934804 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) 30 6 133235400330 20871534474 p4 cofactor5
  have p6 : (∑ i∈Finset.range 42, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) i)=173053287414 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) 36 6 154106934804 18946352610 p5 cofactor6
  have p7 : (∑ i∈Finset.range 48, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) i)=188736243201 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 155239320 47 101 k r) 42 6 173053287414 15682955787 p6 cofactor7
  exact p7


private theorem rank1 : rankKerD 48 48=76048 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem rank2 : rankKerD 46 47=68103 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem arithmetic (q H : ℕ) (hq : q=1 ∨ q=2) (hh : H≤106*q) :
    2097152*(76048*(seed q+1)+1080*(seed q+48*H+1))+188736243201*(seed q+1) <
      207678912915*(seed q+1-q*153)+2097152*(68103*(seed q-H+1-q*139)) := by
  rcases hq with rfl|rfl <;> norm_num [seed] at hh ⊢ <;> omega

attribute [local irreducible] rectCount rankKerD



theorem numeric_surplus (q WF H : ℕ) (hq : q=1 ∨ q=2) (lo : 5504993≤WF) (hh : H≤106*q) :
    2097152*(rankKerD 48 48*(seed q+1)+1080*(seed q+48*H+1))+
      rectCount 1048575 (W-WF) 47 101*(seed q+1) <
      rectCount 1048575 W 48 105*(seed q+1-q*153)+2097152*(rankKerD 46 47*(seed q-H+1-q*139)) := by
  have c : rectCount 1048575 (W-WF) 47 101≤188736243201 :=
    (rect_mono 1048575 (W-WF) 155239320 47 101 (by decide)
      (show W-WF≤155239320 by change 160744313-WF≤155239320; omega)).trans_eq cofactor_dimension
  have src : rectCount 1048575 W 48 105=207678912915 := source_dimension
  rw [rank1,rank2,src]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _).trans_lt (arithmetic q H hq hh)

end ProximityPrize.SubmissionBinaryLower.B6407RectangularLabelBudget
