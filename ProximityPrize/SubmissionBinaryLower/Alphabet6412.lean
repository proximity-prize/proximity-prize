import ProximityPrize.SubmissionBinaryLower.BetaKernelGroupedAlphabetPrice
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.HighFactor6410

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412GroupedAlphabet

open B6407GradedTailInterpolation B6407GroupedTail
open B6407GradedTailPrice (sum6)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2400000

abbrev mG : ℕ := 22500
abbrev sG : ℕ := 3150
abbrev dG : ℕ := 31942
abbrev WG : ℕ := 33494469299
abbrev seedG (q : ℕ) : ℕ := 550000000 * q

def ordinaryG (q k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (k - j) * (seedG q + 1 - q * j)

def colsG (q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (dG + 1), (WG + 1 - 1048575 * j) * (seedG q + 1 - q * j)

def tailFeeG (q : ℕ) : ℕ :=
  4962825 * (2 * (seedG q + 1) + 106 * q * (dG + 1))

theorem select {I : Type*} [DecidableEq I] (E₀ F₀ B₀ : Finset I)
    (big : 95644 ≤ 2*E₀.card+F₀.card+6*B₀.card) :
    ∃ (E F B : Finset I) (half : ℕ), E⊆E₀ ∧ F⊆F₀ ∧ B⊆B₀ ∧
      F.card=2*half ∧
      ((E.card+half+3*B.card=47822) ∨ (E.card=0 ∧ half=0 ∧ B.card=15941)) := by
  by_cases hB : 15941 ≤ B₀.card
  · obtain ⟨B, bs, bc⟩ := Finset.exists_subset_card_eq hB
    exact ⟨∅, ∅, B, 0, Finset.empty_subset _, Finset.empty_subset _, bs, rfl, Or.inr ⟨rfl, rfl, bc⟩⟩
  · let b := B₀.card
    let e := min E₀.card (47822-3*b)
    let h := 47822-3*b-e
    have f : 2*h≤F₀.card := by
      unfold h e b
      omega
    obtain ⟨E,es,ec⟩ := Finset.exists_subset_card_eq (min_le_left E₀.card (47822-3*b))
    obtain ⟨F,fs,fc⟩ := Finset.exists_subset_card_eq f
    refine ⟨E,F,B₀,h,es,fs,subset_rfl,fc,Or.inl ?_⟩
    rw [ec]
    unfold h e b
    omega

def tailDepth {I : Type*} [DecidableEq I] (E : Finset I) (i : I) : ℕ :=
  if i∈E then 3150 else 1575

def degreeCap {I : Type*} [DecidableEq I] (E : Finset I) (i : I) : ℕ :=
  if i∈E then 2 else 4

def primary {I : Type*} [DecidableEq I] (E F B : Finset I) (i : I) : ℕ :=
  mG+(if i∈E∪F then tailDepth E i else 0)+(if i∈B then 9450 else 0)

private theorem full_sum : (∑ l : Fin 3150, (3150-l.val))=4962825 := by decide +kernel

private theorem half_sum : (∑ l : Fin 1575, (1575-l.val))=1241100 := by decide +kernel

private theorem ord_exact (q k : ℕ) (hq : q=1 ∨ q=2) (hk : k≤40000) (val : ℤ)
    (hval : 6 * val = 6 * (k:ℤ) * (k:ℤ) * ((seedG q + 1:ℕ):ℤ) -
        3 * (k:ℤ) * ((k:ℤ) - 1) * ((k:ℤ) * (q:ℤ) + ((seedG q + 1:ℕ):ℤ)) +
        (k:ℤ) * ((k:ℤ) - 1) * (2 * (k:ℤ) - 1) * (q:ℤ)) :
    (ordinaryG q k : ℤ) = val := by
  have fit (j : ℕ) (h : j<k) : q*j≤seedG q+1 := by
    unfold seedG; rcases hq with rfl|rfl <;> omega
  have a := sum6 k k 1 (seedG q+1) q (by intro j hj; simpa using hj.le) fit
  simp only [one_mul] at a
  change 6*(ordinaryG q k:ℤ)=_ at a
  have h6 : 6*(ordinaryG q k:ℤ)=6*val := by
    rw [a, hval]
    ring
  omega

private theorem cols_exact (q : ℕ) (hq : q=1 ∨ q=2) :
    (colsG q : ℤ) = 294228397202604377647650*(q:ℤ)-534971077555425*(q-1) := by
  have w (j : ℕ) (h : j<dG+1) : 1048575*j≤WG+1 := by unfold dG WG at *; omega
  have fit (j : ℕ) (h : j<dG+1) : q*j≤seedG q+1 := by unfold dG seedG at *; rcases hq with rfl|rfl <;> omega
  have a := sum6 (dG+1) (WG+1) 1048575 (seedG q+1) q w fit
  change 6*(colsG q:ℤ)=_ at a
  generalize (colsG q : ℤ)=v at a ⊢
  rcases hq with rfl|rfl <;> norm_num [dG,WG,seedG] at a ⊢ <;> omega

private theorem base_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q mG : ℤ)=139223039315640000*(q:ℤ)-253136250*(q-1) :=
  ord_exact q mG hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,seedG])

private theorem middle_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q 24075 : ℤ)=159395842122248550*(q:ℤ)-289814850*(q-1) :=
  ord_exact q 24075 hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [seedG])

private theorem exc_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q (mG+sG) : ℤ)=180932928960290850*(q:ℤ)-328974075*(q-1) :=
  ord_exact q (mG+sG) hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,sG,seedG])

private theorem forced_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q (mG+3*sG) : ℤ)=280724038487110050*(q:ℤ)-510417225*(q-1) :=
  ord_exact q (mG+3*sG) hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,sG,seedG])

private theorem original_fee (q : ℕ) :
    tailCost (seedG q) dG (106*q) 2 3150=tailFeeG q := by
  unfold tailCost tailFeeG
  rw [full_sum]

theorem paired_cost (q : ℕ) (hq : q=1 ∨ q=2) :
    2*(ordinaryG q 24075+tailCost (seedG q) dG (106*q) 4 1575) ≤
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

theorem surplusG (q e b : ℕ) (hq : q=1 ∨ q=2) (both : e+b≤2097152)
    (charge : e+3*b=47822 ∨ (e=0 ∧ b=15941)) :
    (2097152-e-b)*ordinaryG q mG+e*(ordinaryG q (mG+sG)+tailFeeG q)+b*ordinaryG q (mG+3*sG) < colsG q := by
  apply Int.ofNat_lt.mp
  have hsub : ((2097152-e-b:ℕ):ℤ) = (2097152:ℤ) - (e:ℤ) - (b:ℤ) := by omega
  have hb0 : (0:ℤ) ≤ (b:ℤ) := by positivity
  have he0 : (0:ℤ) ≤ (e:ℤ) := by positivity
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hsub, base_order q hq, exc_order q hq, forced_order q hq, cols_exact q hq]
  unfold tailFeeG
  rcases charge with hch | ⟨rfl, rfl⟩
  · have hchZ : (e:ℤ) + 3*(b:ℤ) = 47822 := by exact_mod_cast hch
    rcases hq with rfl|rfl <;> norm_num [seedG,dG] <;> linarith only [hchZ, hb0, he0]
  · rcases hq with rfl|rfl <;> norm_num [seedG,dG]

theorem source_size (q : ℕ) :
    Fintype.card (B6407GradedTailSource.Columns 1048575 q WG (seedG q) dG)=colsG q := by
  rw [B6407GradedTailSource.column_count,colsG]
  apply Finset.sum_congr rfl
  intro j hj
  have jcap : j≤31942 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a : 1048575*j≤WG := by change 1048575*j≤33494469299; omega
  have b : q*j≤seedG q := by
    unfold seedG
    rw [Nat.mul_comm 550000000 q]
    exact Nat.mul_le_mul_left q (by omega)
  rw [show WG-1048575*j+1=WG+1-1048575*j by omega,
    show seedG q-q*j+1=seedG q+1-q*j by omega]

private theorem primary_fee {I : Type*} [DecidableEq I] [Fintype I] (domain : Fintype.card I=2097152)
    (q : ℕ) (E F B : Finset I) (ef : Disjoint E F) (eb : Disjoint E B) (fb : Disjoint F B) :
    Fintype.card (OrdRows (primary E F B) q (seedG q))=
      (2097152-E.card-F.card-B.card)*ordinaryG q mG+E.card*ordinaryG q (mG+sG)+
        F.card*ordinaryG q 24075+B.card*ordinaryG q (mG+3*sG) := by
  have te : Disjoint (E∪F) B := Finset.disjoint_union_left.mpr ⟨eb,fb⟩
  rw [ord_row_count]
  have row (i : I) :
      (∑ j∈Finset.range (primary E F B i),(primary E F B i-j)*(seedG q-q*j+1)) =
        ordinaryG q (primary E F B i) := by
    unfold ordinaryG
    apply Finset.sum_congr rfl
    intro j hj
    have jr := Finset.mem_range.mp hj
    have b : q*j≤seedG q := by
      unfold seedG
      rw [Nat.mul_comm 550000000 q]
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
  have af : (∑ i∈F,ordinaryG q (primary E F B i))=F.card*ordinaryG q 24075 := by
    rw [show F.card*ordinaryG q 24075=∑ _i∈F,ordinaryG q 24075 by simp [nsmul_eq_mul]]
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
    (half : ℕ) (halves : F.card=2*half)
    (charge : (E.card+half+3*B.card=47822) ∨ (E.card=0 ∧ half=0 ∧ B.card=15941)) :
    Fintype.card (OrdRows (primary E F B) q (seedG q))+
      (∑ i∈E∪F,tailCost (seedG q) dG (106*q) (degreeCap E i) (tailDepth E i)) <
        Fintype.card (B6407GradedTailSource.Columns 1048575 q WG (seedG q) dG) := by
  rw [source_size,primary_fee domain q E F B ef eb fb,Finset.sum_union ef]
  have ae : (∑ i∈E,tailCost (seedG q) dG (106*q) (degreeCap E i) (tailDepth E i))=
      E.card*tailFeeG q := by
    rw [show E.card*tailFeeG q=∑ _i∈E,tailFeeG q by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    simpa [degreeCap,tailDepth,hi] using original_fee q
  have af : (∑ i∈F,tailCost (seedG q) dG (106*q) (degreeCap E i) (tailDepth E i))=
      F.card*tailCost (seedG q) dG (106*q) 4 1575 := by
    rw [show F.card*tailCost (seedG q) dG (106*q) 4 1575=
      ∑ _i∈F,tailCost (seedG q) dG (106*q) 4 1575 by simp [nsmul_eq_mul]]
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
  have orig := surplusG q (E.card+half) B.card hq (by omega)
    (charge.imp (fun h => by omega) (fun ⟨he, hh, hb⟩ => ⟨by omega, hb⟩))
  have paired := Nat.mul_le_mul_left half (paired_cost q hq)
  have rest : 2097152-(E.card+half)-B.card=(2097152-E.card-F.card-B.card)+half := by omega
  rw [rest] at orig
  simp only [halves]
  rw [halves] at orig
  apply lt_of_le_of_lt ?_ orig
  nlinarith only [paired]


#print axioms dimension
end ProximityPrize.SubmissionBinaryLower.B6412GroupedAlphabet
