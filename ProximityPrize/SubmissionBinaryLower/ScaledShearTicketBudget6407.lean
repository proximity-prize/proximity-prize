import ProximityPrize.SubmissionBinaryLower.RectangularScalarBudget6407
import ProximityPrize.SubmissionBinaryLower.RectangularRegular6407
import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearTicketBudget

open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402RegularSystem
open B6407RectangularOrdinate B6407RectangularOrdinateCount
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
set_option Elab.async false

abbrev W : ℕ := 107166395

open B6407RectangularScalarBudget (fastParity parity_eq)

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private theorem source0 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (0+k))=9782859108 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source1 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (4+k))=9187268508 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source2 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (8+k))=8591677908 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source3 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (12+k))=7996087308 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source4 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (16+k))=7400496708 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source5 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (20+k))=6804906108 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source6 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (24+k))=6209315508 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source7 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (28+k))=5613724908 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source8 : (∑ k∈Finset.range 1,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) (32+k))=664413048 := by norm_num [Finset.sum_range_succ,fastParity]

theorem source_dimension : rectCount 1048576 107166395 32 70=62250749112 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=9782859108 := by simpa only [zero_add] using source0
  have p1 : (∑ k∈Finset.range 8,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=18970127616 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) 4 4 9782859108 9187268508 p0 source1
  have p2 : (∑ k∈Finset.range 12,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=27561805524 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) 8 4 18970127616 8591677908 p1 source2
  have p3 : (∑ k∈Finset.range 16,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=35557892832 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) 12 4 27561805524 7996087308 p2 source3
  have p4 : (∑ k∈Finset.range 20,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=42958389540 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) 16 4 35557892832 7400496708 p3 source4
  have p5 : (∑ k∈Finset.range 24,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=49763295648 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) 20 4 42958389540 6804906108 p4 source5
  have p6 : (∑ k∈Finset.range 28,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=55972611156 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) 24 4 49763295648 6209315508 p5 source6
  have p7 : (∑ k∈Finset.range 32,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=61586336064 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) 28 4 55972611156 5613724908 p6 source7
  have p8 : (∑ k∈Finset.range 33,(fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) k)=62250749112 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048576 107166395 32 70 k r) 32 1 61586336064 664413048 p7 source8
  exact p8

private theorem cofactor0 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) (0+k))=8774420834 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor1 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) (4+k))=8212385170 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor2 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) (8+k))=7650349506 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor3 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) (12+k))=7088313842 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor4 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) (16+k))=6526278178 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor5 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) (20+k))=5964242514 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor6 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) (24+k))=5402206850 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor7 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) (28+k))=4270159734 := by norm_num [Finset.sum_range_succ,fastParity]

theorem cofactor_dimension : rectCount 1048575 101656587 31 66=53888356628 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) k)=8774420834 := by simpa only [zero_add] using cofactor0
  have p1 : (∑ k∈Finset.range 8,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) k)=16986806004 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) 4 4 8774420834 8212385170 p0 cofactor1
  have p2 : (∑ k∈Finset.range 12,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) k)=24637155510 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) 8 4 16986806004 7650349506 p1 cofactor2
  have p3 : (∑ k∈Finset.range 16,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) k)=31725469352 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) 12 4 24637155510 7088313842 p2 cofactor3
  have p4 : (∑ k∈Finset.range 20,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) k)=38251747530 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) 16 4 31725469352 6526278178 p3 cofactor4
  have p5 : (∑ k∈Finset.range 24,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) k)=44215990044 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) 20 4 38251747530 5964242514 p4 cofactor5
  have p6 : (∑ k∈Finset.range 28,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) k)=49618196894 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) 24 4 44215990044 5402206850 p5 cofactor6
  have p7 : (∑ k∈Finset.range 32,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) k)=53888356628 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101656587 31 66 k r) 28 4 49618196894 4270159734 p6 cofactor7
  exact p7

theorem numeric_surplus :
    2097152*(rankKerD 32 32+480)+rectCount 1048575 (W-5510000+192) 31 66 <
      rectCount 1048576 W 32 70+2097152*rankKerD 30 31 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq, ←B6401IntSmallCerts.rankKerDFast_eq,
    source_dimension,show W-5510000+192=101656587 by decide,cofactor_dimension]
  decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearTicketBudget
