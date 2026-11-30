import ProximityPrize.SubmissionBinaryLower.BetaKernelGroupedTail
import ProximityPrize.SubmissionBinaryLower.GradedTailPrice6407
set_option Elab.async false

open Lean Elab Command

namespace ProximityPrize.SubmissionBinaryLower.B6407GroupedAlphabet

open B6407GradedTailPrice B6407GradedTailInterpolation B6407GroupedTail
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2400000


theorem select {I : Type*} [DecidableEq I] (E₀ F₀ B₀ : Finset I)
    (big : 60000 ≤ 2*E₀.card+F₀.card+6*B₀.card) :
    ∃ (E F B : Finset I) (half : ℕ), E⊆E₀ ∧ F⊆F₀ ∧ B⊆B₀ ∧
      F.card=2*half ∧ E.card+half+3*B.card=30000 := by
  let b := min B₀.card 10000
  let e := min E₀.card (30000-3*b)
  let h := 30000-3*b-e
  have f : 2*h≤F₀.card := by
    unfold h e b
    omega
  obtain ⟨B,bs,bc⟩ := Finset.exists_subset_card_eq (min_le_left B₀.card 10000)
  obtain ⟨E,es,ec⟩ := Finset.exists_subset_card_eq (min_le_left E₀.card (30000-3*b))
  obtain ⟨F,fs,fc⟩ := Finset.exists_subset_card_eq f
  refine ⟨E,F,B,h,es,fs,bs,fc,?_⟩
  rw [ec,bc]
  unfold h e b
  omega

def tailDepth {I : Type*} [DecidableEq I] (E : Finset I) (i : I) : ℕ :=
  if i∈E then 900 else 450

def degreeCap {I : Type*} [DecidableEq I] (E : Finset I) (i : I) : ℕ :=
  if i∈E then 2 else 4

def primary {I : Type*} [DecidableEq I] (E F B : Finset I) (i : I) : ℕ :=
  m+(if i∈E∪F then tailDepth E i else 0)+(if i∈B then 2700 else 0)

private theorem half_sum : (∑ l : Fin 450, (450-l.val))=101475 := by decide +kernel

private theorem middle_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinary q 6950 : ℤ)=1328453948760050*(q:ℤ)-24154725*(q-1) := by
  have fit (j : ℕ) (h : j<6950) : q*j≤seed q+1 := by
    unfold seed
    rw [Nat.mul_comm 55000000 q]
    exact (Nat.mul_le_mul_left q (by omega : j≤55000000)).trans (Nat.le_add_right _ _)
  have a := sum6 6950 6950 1 (seed q+1) q (by intro j hj; simpa using hj.le) fit
  simp only [one_mul] at a
  change 6*(ordinary q 6950:ℤ)=_ at a
  generalize (ordinary q 6950 : ℤ)=v at a ⊢
  rcases hq with rfl|rfl <;> norm_num [seed] at a ⊢ <;> omega

private theorem original_fee (q : ℕ) :
    tailCost (seed q) d (120*q) 2 900=tailFee q := by
  unfold tailCost
  rw [show (∑ l : Fin 900, (900-l.val))=405450 from tail_sum]

theorem paired_cost (q : ℕ) (hq : q=1 ∨ q=2) :
    2*(ordinary q 6950+tailCost (seed q) d (120*q) 4 450) ≤
      ordinary q (m+s)+tailFee q+ordinary q m := by
  obtain ⟨_,base,exception,_⟩ := numeric q hq
  have mid := middle_order q hq
  apply (Int.ofNat_le).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [base,exception,mid]
  unfold tailCost
  rw [half_sum]
  rcases hq with rfl|rfl <;> norm_num [seed,d,tailFee]

theorem source_size (q : ℕ) :
    Fintype.card (B6407GradedTailSource.Columns 1048575 q W (seed q) d)=cols q := by
  rw [B6407GradedTailSource.column_count,cols]
  apply Finset.sum_congr rfl
  intro j hj
  have jcap : j≤9214 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a : 1048575*j≤W := by change 1048575*j≤9662268499; omega
  have b : q*j≤seed q := by
    unfold seed
    rw [Nat.mul_comm 55000000 q]
    exact Nat.mul_le_mul_left q (by omega)
  rw [show W-1048575*j+1=W+1-1048575*j by omega,
    show seed q-q*j+1=seed q+1-q*j by omega]

private theorem primary_fee {I : Type*} [DecidableEq I] [Fintype I] (domain : Fintype.card I=2097152)
    (q : ℕ) (E F B : Finset I) (ef : Disjoint E F) (eb : Disjoint E B) (fb : Disjoint F B) :
    Fintype.card (OrdRows (primary E F B) q (seed q))=
      (2097152-E.card-F.card-B.card)*ordinary q m+E.card*ordinary q (m+s)+
        F.card*ordinary q 6950+B.card*ordinary q (m+3*s) := by
  have te : Disjoint (E∪F) B := Finset.disjoint_union_left.mpr ⟨eb,fb⟩
  rw [ord_row_count]
  have row (i : I) :
      (∑ j∈Finset.range (primary E F B i),(primary E F B i-j)*(seed q-q*j+1)) =
        ordinary q (primary E F B i) := by
    unfold ordinary
    apply Finset.sum_congr rfl
    intro j hj
    have jr := Finset.mem_range.mp hj
    have b : q*j≤seed q := by
      unfold seed
      rw [Nat.mul_comm 55000000 q]
      apply Nat.mul_le_mul_left
      unfold primary tailDepth m at jr
      split_ifs at jr <;> omega
    rw [show seed q-q*j+1=seed q+1-q*j by omega]
  simp only [row]
  let R := (Finset.univ : Finset I) \ ((E∪F)∪B)
  have part : (Finset.univ : Finset I)=R∪((E∪F)∪B) := by simp [R,Finset.sdiff_union_of_subset]
  have split : Disjoint R ((E∪F)∪B) := Finset.sdiff_disjoint
  have rc : R.card=2097152-E.card-F.card-B.card := by
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,domain,
      Finset.card_union_of_disjoint te,Finset.card_union_of_disjoint ef,Nat.sub_sub,Nat.sub_sub]
    omega
  rw [part,Finset.sum_union split,Finset.sum_union te,Finset.sum_union ef]
  have ar : (∑ i∈R,ordinary q (primary E F B i))=R.card*ordinary q m := by
    rw [show R.card*ordinary q m=∑ _i∈R,ordinary q m by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have n := (Finset.mem_sdiff.mp hi).2
    have ab : i∉B := fun h => n (Finset.mem_union_right _ h)
    have atail : i∉E∪F := fun h => n (Finset.mem_union_left _ h)
    simp [primary,atail,ab]
  have ae : (∑ i∈E,ordinary q (primary E F B i))=E.card*ordinary q (m+s) := by
    rw [show E.card*ordinary q (m+s)=∑ _i∈E,ordinary q (m+s) by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have nb : i∉B := fun hb => Finset.disjoint_left.mp eb hi hb
    simp [primary,tailDepth,hi,nb,s]
  have af : (∑ i∈F,ordinary q (primary E F B i))=F.card*ordinary q 6950 := by
    rw [show F.card*ordinary q 6950=∑ _i∈F,ordinary q 6950 by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have ne : i∉E := fun he => Finset.disjoint_left.mp ef he hi
    have nb : i∉B := fun hb => Finset.disjoint_left.mp fb hi hb
    simp [primary,tailDepth,ne,hi,nb,m]
  have ab : (∑ i∈B,ordinary q (primary E F B i))=B.card*ordinary q (m+3*s) := by
    rw [show B.card*ordinary q (m+3*s)=∑ _i∈B,ordinary q (m+3*s) by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have n : i∉E∪F := fun he => Finset.disjoint_left.mp te he hi
    simp [primary,hi,n,s]
  rw [ar,ae,af,ab,rc]
  ring

theorem dimension {I : Type*} [DecidableEq I] [Fintype I] (domain : Fintype.card I=2097152)
    (q : ℕ) (hq : q=1 ∨ q=2) (E F B : Finset I)
    (ef : Disjoint E F) (eb : Disjoint E B) (fb : Disjoint F B)
    (half : ℕ) (halves : F.card=2*half) (charge : E.card+half+3*B.card=30000) :
    Fintype.card (OrdRows (primary E F B) q (seed q))+
      (∑ i∈E∪F,tailCost (seed q) d (120*q) (degreeCap E i) (tailDepth E i)) <
        Fintype.card (B6407GradedTailSource.Columns 1048575 q W (seed q) d) := by
  rw [source_size,primary_fee domain q E F B ef eb fb,Finset.sum_union ef]
  have ae : (∑ i∈E,tailCost (seed q) d (120*q) (degreeCap E i) (tailDepth E i))=
      E.card*tailFee q := by
    rw [show E.card*tailFee q=∑ _i∈E,tailFee q by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    simpa [degreeCap,tailDepth,hi] using original_fee q
  have af : (∑ i∈F,tailCost (seed q) d (120*q) (degreeCap E i) (tailDepth E i))=
      F.card*tailCost (seed q) d (120*q) 4 450 := by
    rw [show F.card*tailCost (seed q) d (120*q) 4 450=
      ∑ _i∈F,tailCost (seed q) d (120*q) 4 450 by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have ne : i∉E := fun he => Finset.disjoint_left.mp ef he hi
    simp [degreeCap,tailDepth,ne]
  rw [ae,af]
  have full : E.card+F.card+B.card≤2097152 := by
    have t := (Finset.card_le_univ ((E∪F)∪B))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨eb,fb⟩),
      Finset.card_union_of_disjoint ef,domain] at t
    exact t
  have orig := surplus q (E.card+half) B.card hq (by omega) (by omega)
  have paired := Nat.mul_le_mul_left half (paired_cost q hq)
  have rest : 2097152-(E.card+half)-B.card=(2097152-E.card-F.card-B.card)+half := by omega
  rw [rest] at orig
  simp only [halves]
  rw [halves] at orig
  apply lt_of_le_of_lt ?_ orig
  nlinarith only [paired]


end ProximityPrize.SubmissionBinaryLower.B6407GroupedAlphabet
