import ProximityPrize.SubmissionBinaryLower.RectangularOrdinateCount6407
import ProximityPrize.SubmissionBinaryLower.RectangularRegular6407
import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularScalarBudget

open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402RegularSystem
open B6407RectangularOrdinate B6407RectangularOrdinateCount
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
set_option Elab.async false

abbrev W : ℕ := 107162875

private theorem block_sum (w r t : ℕ) (h : t≤r/(2*w)) :
    (∑ b∈Finset.range (t+1),((r-2*b*w)/2+1))=(t+1)*(r/2+1)-w*t*(t+1)/2 := by
  let c := r/2+1
  have lo (b : ℕ) (hb : b∈Finset.range (t+1)) : 2*(b*w)≤r := by
    have le := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)).trans h
    have h₁ := Nat.mul_le_mul_right (2*w) le
    have h₂ := Nat.div_mul_le_self r (2*w)
    have e : b*(2*w)=2*(b*w) := by ring
    rw [e] at h₁
    exact h₁.trans h₂
  have term (b : ℕ) (hb : b∈Finset.range (t+1)) : (r-2*b*w)/2+1=c-b*w := by
    have le := lo b hb
    rw [show 2*b*w=2*(b*w) by ring]
    unfold c
    omega
  rw [Finset.sum_congr rfl term]
  have mass : (∑ b∈Finset.range (t+1),(c-b*w))+(∑ b∈Finset.range (t+1),b*w)=(t+1)*c := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _b∈Finset.range (t+1),c := by
        apply Finset.sum_congr rfl
        intro b hb
        have le := lo b hb
        unfold c
        omega
      _ = _ := by simp [nsmul_eq_mul]
  rw [←Finset.sum_mul,Finset.sum_range_id,Nat.add_sub_cancel] at mass
  have eq : ((t+1)*t/2)*w=w*t*(t+1)/2 := by
    have ev : 2∣(t+1)*t := by
      rw [mul_comm]
      exact even_iff_two_dvd.mp (Nat.even_mul_succ_self t)
    rw [show w*t*(t+1)=w*((t+1)*t) by ring,Nat.mul_div_assoc w ev,mul_comm w]
  rw [eq] at mass
  exact Nat.eq_sub_of_add_eq mass

def fastParity (w W s d k r : ℕ) : ℕ :=
  if k+r≤s ∧ k*(w-1)+r*w≤W ∧ r≤d then
    let rem := W-(k*(w-1)+r*w)
    let t := min (rem/(2*w)) ((d-r)/2)
    (t+1)*(rem/2+1)-w*t*(t+1)/2
  else 0

theorem parity_eq (w W s d k r : ℕ) : parityCount w W s d k r=fastParity w W s d k r := by
  unfold parityCount fastParity
  split_ifs with h
  · exact block_sum _ _ _ (min_le_left _ _)
  · rfl


private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private theorem source0 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (0+i))=9782364450 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source1 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (4+i))=9186774418 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source2 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (8+i))=8591184386 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source3 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (12+i))=7995594354 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source4 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (16+i))=7400004322 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source5 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (20+i))=6804414290 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source6 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (24+i))=6208824258 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source7 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (28+i))=5613234226 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem source8 : (∑ i∈Finset.range 1, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) (32+i))=664350894 := by norm_num [Finset.sum_range_succ,fastParity]

private theorem source_dimension : rectCount 1048575 107162875 32 70=62246745598 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=9782364450 := by simpa only [zero_add] using source0
  have p1 : (∑ i∈Finset.range 8, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=18969138868 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) 4 4 9782364450 9186774418 p0 source1
  have p2 : (∑ i∈Finset.range 12, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=27560323254 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) 8 4 18969138868 8591184386 p1 source2
  have p3 : (∑ i∈Finset.range 16, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=35555917608 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) 12 4 27560323254 7995594354 p2 source3
  have p4 : (∑ i∈Finset.range 20, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=42955921930 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) 16 4 35555917608 7400004322 p3 source4
  have p5 : (∑ i∈Finset.range 24, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=49760336220 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) 20 4 42955921930 6804414290 p4 source5
  have p6 : (∑ i∈Finset.range 28, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=55969160478 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) 24 4 49760336220 6208824258 p5 source6
  have p7 : (∑ i∈Finset.range 32, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=61582394704 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) 28 4 55969160478 5613234226 p6 source7
  have p8 : (∑ i∈Finset.range 33, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) i)=62246745598 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 107162875 32 70 k r) 32 1 61582394704 664350894 p7 source8
  exact p8

private theorem cofactor0 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) (0+i))=8774553226 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor1 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) (4+i))=8212517562 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor2 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) (8+i))=7650481898 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor3 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) (12+i))=7088446234 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor4 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) (16+i))=6526410570 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor5 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) (20+i))=5964374906 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor6 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) (24+i))=5402339242 := by norm_num [Finset.sum_range_succ,fastParity]
private theorem cofactor7 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) (28+i))=4270275330 := by norm_num [Finset.sum_range_succ,fastParity]

private theorem cofactor_dimension : rectCount 1048575 101657575 31 66=53889398968 := by
  unfold rectCount
  simp only [parity_eq]
  have p0 : (∑ i∈Finset.range 4, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) i)=8774553226 := by simpa only [zero_add] using cofactor0
  have p1 : (∑ i∈Finset.range 8, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) i)=16987070788 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) 4 4 8774553226 8212517562 p0 cofactor1
  have p2 : (∑ i∈Finset.range 12, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) i)=24637552686 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) 8 4 16987070788 7650481898 p1 cofactor2
  have p3 : (∑ i∈Finset.range 16, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) i)=31725998920 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) 12 4 24637552686 7088446234 p2 cofactor3
  have p4 : (∑ i∈Finset.range 20, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) i)=38252409490 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) 16 4 31725998920 6526410570 p3 cofactor4
  have p5 : (∑ i∈Finset.range 24, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) i)=44216784396 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) 20 4 38252409490 5964374906 p4 cofactor5
  have p6 : (∑ i∈Finset.range 28, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) i)=49619123638 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) 24 4 44216784396 5402339242 p5 cofactor6
  have p7 : (∑ i∈Finset.range 32, (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) i)=53889398968 := join (fun k => ∑ r∈Finset.range 2,fastParity 1048575 101657575 31 66 k r) 28 4 49619123638 4270275330 p6 cofactor7
  exact p7

private theorem rank1 : rankKerD 32 32=22880 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem rank2 : rankKerD 30 31=19375 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

attribute [local irreducible] rectCount

theorem card_fintype_eq {D : Type*} (p q : Fintype D) :
    @Fintype.card D p=@Fintype.card D q :=
  @Fintype.card_congr D D p q (Equiv.refl D)

theorem transfer_surplus {A B C D E : Type*} (N : ℕ)
    {a a' : Fintype A} {b b' : Fintype B} {c c' : Fintype C}
    {d d' : Fintype D} {e e' : Fintype E}
    (h : N * ((@Fintype.card A a)+(@Fintype.card B b))+(@Fintype.card C c) <
      (@Fintype.card D d)+N*(@Fintype.card E e)) :
    N * ((@Fintype.card A a')+(@Fintype.card B b'))+(@Fintype.card C c') <
      (@Fintype.card D d')+N*(@Fintype.card E e') := by
  rw [card_fintype_eq a' a,card_fintype_eq b' b,card_fintype_eq c' c,
    card_fintype_eq d' d,card_fintype_eq e' e]
  exact h

theorem numeric_surplus (WF : ℕ) (lo : 5505300≤WF) :
    2097152*(rankKerD 32 32+480)+rectCount 1048575 (W-WF) 31 66 <
      rectCount 1048575 W 32 70+2097152*rankKerD 30 31 := by
  have c : rectCount 1048575 (W-WF) 31 66≤53889398968 :=
    (rect_mono 1048575 (W-WF) 101657575 31 66 (by decide)
      (show W-WF≤101657575 by change 107162875-WF≤101657575; omega)).trans_eq cofactor_dimension
  have src : rectCount 1048575 W 32 70=62246745598 := source_dimension
  rw [rank1,rank2,src]
  exact (Nat.add_le_add_left c _).trans_lt (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6407RectangularScalarBudget
