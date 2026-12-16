import ProximityPrize.SubmissionBinaryLower.GroupOfBetaKernelGroupedTail
import ProximityPrize.SubmissionBinaryLower.GradedTailPrice6407
set_option Elab.async false

open Lean Elab Command

namespace ProximityPrize.SubmissionBinaryLower.B6407GroupedAlphabet

open B6407GradedTailInterpolation B6407GroupedTail
open B6407GradedTailPrice (sum6)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2400000

abbrev mG : ℕ := 10000
abbrev sG : ℕ := 1400
abbrev dG : ℕ := 14179
abbrev WG : ℕ := 14868469999
abbrev seedG (q : ℕ) : ℕ := 500000000 * q

def ordinaryG (q k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (k - j) * (seedG q + 1 - q * j)

def colsG (q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (dG + 1), (WG + 1 - 1048575 * j) * (seedG q + 1 - q * j)

def tailFeeG (q : ℕ) : ℕ :=
  980700 * (2 * (seedG q + 1) + 120 * q * (dG + 1))

theorem select {I : Type*} [DecidableEq I] (E₀ F₀ B₀ : Finset I)
    (big : 65400 ≤ 2*E₀.card+F₀.card+6*B₀.card) :
    ∃ (E F B : Finset I) (half : ℕ), E⊆E₀ ∧ F⊆F₀ ∧ B⊆B₀ ∧
      F.card=2*half ∧ E.card+half+3*B.card=32700 := by
  let b := min B₀.card 10900
  let e := min E₀.card (32700-3*b)
  let h := 32700-3*b-e
  have f : 2*h≤ F₀.card := by
    unfold h e b
    omega
  obtain ⟨B,bs,bc⟩ := Finset.exists_subset_card_eq (min_le_left B₀.card 10900)
  obtain ⟨E,es,ec⟩ := Finset.exists_subset_card_eq (min_le_left E₀.card (32700-3*b))
  obtain ⟨F,fs,fc⟩ := Finset.exists_subset_card_eq f
  refine ⟨E,F,B,h,es,fs,bs,fc,?_⟩
  rw [ec,bc]
  unfold h e b
  omega

def tailDepth {I : Type*} [DecidableEq I] (E : Finset I) (i : I) : ℕ :=
  if i∈E then 1400 else 700

def degreeCap {I : Type*} [DecidableEq I] (E : Finset I) (i : I) : ℕ :=
  if i∈E then 2 else 4

def primary {I : Type*} [DecidableEq I] (E F B : Finset I) (i : I) : ℕ :=
  mG+(if i∈E∪F then tailDepth E i else 0)+(if i∈B then 4200 else 0)

private theorem full_sum : (∑ l : Fin 1400, (1400-l.val))=980700 := by decide +kernel

private theorem half_sum : (∑ l : Fin 700, (700-l.val))=245350 := by decide +kernel

private theorem ord_exact (q k : ℕ) (hq : q=1 ∨ q=2) (hk : k≤20000) (val : ℤ)
    (hval : 6 * val = 6 * (k:ℤ) * (k:ℤ) * ((seedG q + 1:ℕ):ℤ) -
        3 * (k:ℤ) * ((k:ℤ) - 1) * ((k:ℤ) * (q:ℤ) + ((seedG q + 1:ℕ):ℤ)) +
        (k:ℤ) * ((k:ℤ) - 1) * (2 * (k:ℤ) - 1) * (q:ℤ)) :
    (ordinaryG q k : ℤ) = val := by
  have fit (j : ℕ) (h : j< k) : q*j≤ seedG q+1 := by
    unfold seedG; rcases hq with rfl|rfl <;> omega
  have a := sum6 k k 1 (seedG q+1) q (by intro j hj; simpa using hj.le) fit
  simp only [one_mul] at a
  change 6*(ordinaryG q k:ℤ)=_ at a
  have h6 : 6*(ordinaryG q k:ℤ)=6*val := by
    rw [a, hval]
    ring
  omega

private theorem cols_exact (q : ℕ) (hq : q=1 ∨ q=2) :
    (colsG q : ℤ) = 52710798394822213399000*(q:ℤ)-105422593081750*(q-1) := by
  have w (j : ℕ) (h : j< dG+1) : 1048575*j≤ WG+1 := by unfold dG WG at *; omega
  have fit (j : ℕ) (h : j< dG+1) : q*j≤ seedG q+1 := by unfold dG seedG at *; rcases hq with rfl|rfl <;> omega
  have a := sum6 (dG+1) (WG+1) 1048575 (seedG q+1) q w fit
  change 6*(colsG q:ℤ)=_ at a
  generalize (colsG q : ℤ)=v at a ⊢
  rcases hq with rfl|rfl <;> norm_num [dG,WG,seedG] at a ⊢ <;> omega

private theorem base_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q mG : ℤ)=25002333383340000*(q:ℤ)-50005000*(q-1) :=
  ord_exact q mG hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,seedG])

private theorem middle_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q 10700 : ℤ)=28624970883418800*(q:ℤ)-57250350*(q-1) :=
  ord_exact q 10700 hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [seedG])

private theorem exc_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q (mG+sG) : ℤ)=32492603140987600*(q:ℤ)-64985700*(q-1) :=
  ord_exact q (mG+sG) hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,sG,seedG])

private theorem forced_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q (mG+3*sG) : ℤ)=50413072886162800*(q:ℤ)-100827100*(q-1) :=
  ord_exact q (mG+3*sG) hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,sG,seedG])

private theorem original_fee (q : ℕ) :
    tailCost (seedG q) dG (120*q) 2 1400=tailFeeG q := by
  unfold tailCost tailFeeG
  rw [full_sum]

theorem paired_cost (q : ℕ) (hq : q=1 ∨ q=2) :
    2*(ordinaryG q 10700+tailCost (seedG q) dG (120*q) 4 700) ≤
      ordinaryG q (mG+sG)+tailFeeG q+ordinaryG q mG := by
  have base := base_order q hq
  have exception := exc_order q hq
  have mid := middle_order q hq
  apply (Int.ofNat_le).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [base,exception,mid]
  unfold tailCost
  rw [half_sum]
  rcases hq with rfl|rfl <;> norm_num [seedG,dG,tailFeeG]

theorem surplusG (q e b : ℕ) (hq : q=1 ∨ q=2) (both : e+b≤2097152) (charge : e+3*b=32700) :
    (2097152-e-b)*ordinaryG q mG+e*(ordinaryG q (mG+sG)+tailFeeG q)+b*ordinaryG q (mG+3*sG) < colsG q := by
  apply Int.ofNat_lt.mp
  have hsub : ((2097152-e-b:ℕ):ℤ) = (2097152:ℤ) - (e:ℤ) - (b:ℤ) := by omega
  have hch : (e:ℤ) + 3*(b:ℤ) = 32700 := by exact_mod_cast charge
  have hb0 : (0:ℤ) ≤ (b:ℤ) := by positivity
  have he0 : (0:ℤ) ≤ (e:ℤ) := by positivity
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hsub, base_order q hq, exc_order q hq, forced_order q hq, cols_exact q hq]
  unfold tailFeeG
  rcases hq with rfl|rfl <;> norm_num [seedG,dG] <;> linarith only [hch, hb0, he0]

theorem source_size (q : ℕ) :
    Fintype.card (B6407GradedTailSource.Columns 1048575 q WG (seedG q) dG)=colsG q := by
  rw [B6407GradedTailSource.column_count,colsG]
  apply Finset.sum_congr rfl
  intro j hj
  have jcap : j≤14179 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a : 1048575*j≤ WG := by change 1048575*j≤14868469999; omega
  have b : q*j≤ seedG q := by
    unfold seedG
    rw [Nat.mul_comm 500000000 q]
    exact Nat.mul_le_mul_left q (by omega)
  rw [show WG-1048575*j+1=WG+1-1048575*j by omega,
    show seedG q-q*j+1=seedG q+1-q*j by omega]

private theorem primary_fee {I : Type*} [DecidableEq I] [Fintype I] (domain : Fintype.card I=2097152)
    (q : ℕ) (E F B : Finset I) (ef : Disjoint E F) (eb : Disjoint E B) (fb : Disjoint F B) :
    Fintype.card (OrdRows (primary E F B) q (seedG q))=
      (2097152-E.card-F.card-B.card)*ordinaryG q mG+E.card*ordinaryG q (mG+sG)+
        F.card*ordinaryG q 10700+B.card*ordinaryG q (mG+3*sG) := by
  have te : Disjoint (E∪F) B := Finset.disjoint_union_left.mpr ⟨eb,fb⟩
  rw [ord_row_count]
  have row (i : I) :
      (∑ j∈Finset.range (primary E F B i),(primary E F B i-j)*(seedG q-q*j+1)) =
        ordinaryG q (primary E F B i) := by
    unfold ordinaryG
    apply Finset.sum_congr rfl
    intro j hj
    have jr := Finset.mem_range.mp hj
    have b : q*j≤ seedG q := by
      unfold seedG
      rw [Nat.mul_comm 500000000 q]
      apply Nat.mul_le_mul_left
      unfold primary tailDepth mG at jr
      split_ifs at jr <;> omega
    rw [show seedG q-q*j+1=seedG q+1-q*j by omega]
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
  have ar : (∑ i∈R,ordinaryG q (primary E F B i))=R.card*ordinaryG q mG := by
    rw [show R.card*ordinaryG q mG=∑ _i∈R,ordinaryG q mG by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have n := (Finset.mem_sdiff.mp hi).2
    have ab : i∉B := fun h => n (Finset.mem_union_right _ h)
    have atail : i∉E∪F := fun h => n (Finset.mem_union_left _ h)
    simp [primary,atail,ab]
  have ae : (∑ i∈E,ordinaryG q (primary E F B i))=E.card*ordinaryG q (mG+sG) := by
    rw [show E.card*ordinaryG q (mG+sG)=∑ _i∈E,ordinaryG q (mG+sG) by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have nb : i∉B := fun hb => Finset.disjoint_left.mp eb hi hb
    simp [primary,tailDepth,hi,nb,sG]
  have af : (∑ i∈F,ordinaryG q (primary E F B i))=F.card*ordinaryG q 10700 := by
    rw [show F.card*ordinaryG q 10700=∑ _i∈F,ordinaryG q 10700 by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have ne : i∉E := fun he => Finset.disjoint_left.mp ef he hi
    have nb : i∉B := fun hb => Finset.disjoint_left.mp fb hi hb
    simp [primary,tailDepth,ne,hi,nb,mG]
  have ab : (∑ i∈B,ordinaryG q (primary E F B i))=B.card*ordinaryG q (mG+3*sG) := by
    rw [show B.card*ordinaryG q (mG+3*sG)=∑ _i∈B,ordinaryG q (mG+3*sG) by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    have n : i∉E∪F := fun he => Finset.disjoint_left.mp te he hi
    simp [primary,hi,n,sG]
  rw [ar,ae,af,ab,rc]
  ring

theorem dimension {I : Type*} [DecidableEq I] [Fintype I] (domain : Fintype.card I=2097152)
    (q : ℕ) (hq : q=1 ∨ q=2) (E F B : Finset I)
    (ef : Disjoint E F) (eb : Disjoint E B) (fb : Disjoint F B)
    (half : ℕ) (halves : F.card=2*half) (charge : E.card+half+3*B.card=32700) :
    Fintype.card (OrdRows (primary E F B) q (seedG q))+
      (∑ i∈E∪F,tailCost (seedG q) dG (120*q) (degreeCap E i) (tailDepth E i)) <
        Fintype.card (B6407GradedTailSource.Columns 1048575 q WG (seedG q) dG) := by
  rw [source_size,primary_fee domain q E F B ef eb fb,Finset.sum_union ef]
  have ae : (∑ i∈E,tailCost (seedG q) dG (120*q) (degreeCap E i) (tailDepth E i))=
      E.card*tailFeeG q := by
    rw [show E.card*tailFeeG q=∑ _i∈E,tailFeeG q by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    simpa [degreeCap,tailDepth,hi] using original_fee q
  have af : (∑ i∈F,tailCost (seedG q) dG (120*q) (degreeCap E i) (tailDepth E i))=
      F.card*tailCost (seedG q) dG (120*q) 4 700 := by
    rw [show F.card*tailCost (seedG q) dG (120*q) 4 700=
      ∑ _i∈F,tailCost (seedG q) dG (120*q) 4 700 by simp [nsmul_eq_mul]]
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
  have orig := surplusG q (E.card+half) B.card hq (by omega) (by omega)
  have paired := Nat.mul_le_mul_left half (paired_cost q hq)
  have rest : 2097152-(E.card+half)-B.card=(2097152-E.card-F.card-B.card)+half := by omega
  rw [rest] at orig
  simp only [halves]
  rw [halves] at orig
  apply lt_of_le_of_lt ?_ orig
  nlinarith only [paired]

end ProximityPrize.SubmissionBinaryLower.B6407GroupedAlphabet
