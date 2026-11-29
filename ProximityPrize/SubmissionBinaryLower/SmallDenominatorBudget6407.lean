import ProximityPrize.SubmissionBinaryLower.ScaledShearTicketBudget6407
import ProximityPrize.SubmissionBinaryLower.RectangularRegular6407
import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SmallDenominatorBudget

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

private theorem source0 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (0+k))=9782755448 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source1 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (4+k))=9187153488 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source2 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (8+k))=8591551528 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source3 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (12+k))=7995949568 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source4 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (16+k))=7400347608 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source5 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (20+k))=6804745648 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source6 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (24+k))=6209143688 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source7 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (28+k))=5613541728 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source8 : (∑ k∈Finset.range 1,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) (32+k))=664388928 := by norm_num [Finset.sum_range_succ,fastParity]

theorem source_dimension : rectCount 1048596 107166395 32 70=62249577632 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=9782755448 := by simpa only [zero_add] using source0
  have p1 : (∑ k∈Finset.range 8,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=18969908936 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) 4 4 9782755448 9187153488 p0 source1
  have p2 : (∑ k∈Finset.range 12,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=27561460464 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) 8 4 18969908936 8591551528 p1 source2
  have p3 : (∑ k∈Finset.range 16,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=35557410032 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) 12 4 27561460464 7995949568 p2 source3
  have p4 : (∑ k∈Finset.range 20,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=42957757640 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) 16 4 35557410032 7400347608 p3 source4
  have p5 : (∑ k∈Finset.range 24,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=49762503288 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) 20 4 42957757640 6804745648 p4 source5
  have p6 : (∑ k∈Finset.range 28,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=55971646976 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) 24 4 49762503288 6209143688 p5 source6
  have p7 : (∑ k∈Finset.range 32,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=61585188704 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) 28 4 55971646976 5613541728 p6 source7
  have p8 : (∑ k∈Finset.range 33,(fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) k)=62249577632 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048596 107166395 32 70 k r) 32 1 61585188704 664388928 p7 source8
  exact p8

private theorem cofactor0 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) (0+k))=8774935394 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor1 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) (4+k))=8212899730 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor2 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) (8+k))=7650864066 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor3 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) (12+k))=7088828402 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor4 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) (16+k))=6526792738 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor5 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) (20+k))=5964757074 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor6 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) (24+k))=5402721410 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor7 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) (28+k))=4270609014 := by norm_num [Finset.sum_range_succ,fastParity]

theorem cofactor_dimension : rectCount 1048575 101660427 31 66=53892407828 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ k∈Finset.range 4,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) k)=8774935394 := by simpa only [zero_add] using cofactor0
  have p1 : (∑ k∈Finset.range 8,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) k)=16987835124 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) 4 4 8774935394 8212899730 p0 cofactor1
  have p2 : (∑ k∈Finset.range 12,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) k)=24638699190 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) 8 4 16987835124 7650864066 p1 cofactor2
  have p3 : (∑ k∈Finset.range 16,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) k)=31727527592 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) 12 4 24638699190 7088828402 p2 cofactor3
  have p4 : (∑ k∈Finset.range 20,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) k)=38254320330 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) 16 4 31727527592 6526792738 p3 cofactor4
  have p5 : (∑ k∈Finset.range 24,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) k)=44219077404 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) 20 4 38254320330 5964757074 p4 cofactor5
  have p6 : (∑ k∈Finset.range 28,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) k)=49621798814 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) 24 4 44219077404 5402721410 p5 cofactor6
  have p7 : (∑ k∈Finset.range 32,(fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) k)=53892407828 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101660427 31 66 k r) 28 4 49621798814 4270609014 p6 cofactor7
  exact p7

private theorem weight_anti (w w' W s d : ℕ) (pos : 0<w) (le : w≤w') :
    rectCount w' W s d≤rectCount w W s d := by
  rw [←rect_card,←rect_card]
  apply Finset.card_le_card
  rintro ⟨k,r,t,x⟩ h
  have pos' := pos.trans_le le
  rw [mem_rectangle_iff _ _ _ _ _ _ _ _ pos',mem_kerDIdxFinset_iff _ _ _ pos'] at h
  rw [mem_rectangle_iff _ _ _ _ _ _ _ _ pos,mem_kerDIdxFinset_iff _ _ _ pos]
  refine ⟨⟨h.1.1,h.1.2.1,?_⟩,h.2⟩
  have l := Nat.mul_le_mul_left k (Nat.sub_le_sub_right le 1)
  have m := Nat.mul_le_mul_left (2*t) le
  have n := Nat.mul_le_mul_left r le
  omega

theorem numeric_surplus (t : ℕ) (ht : t≤21) :
    2097152*(rankKerD 32 32+480)+rectCount 1048575 (W-5510000+192*t) 31 66 <
      rectCount (1048575+t) W 32 70+2097152*rankKerD 30 31 := by
  have src := weight_anti (1048575+t) 1048596 W 32 70 (by omega) (by omega)
  have cof := rect_mono 1048575 (W-5510000+192*t) 101660427 31 66 (by decide)
    (by change 107166395-5510000+192*t≤101660427; omega)
  rw [source_dimension] at src
  rw [cofactor_dimension] at cof
  apply (Nat.add_le_add_left cof _).trans_lt
  apply LT.lt.trans_le _ (Nat.add_le_add_right src _)
  rw [←B6401IntSmallCerts.rankKerDFast_eq,←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6407SmallDenominatorBudget
