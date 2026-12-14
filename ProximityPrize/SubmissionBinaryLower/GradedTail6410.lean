-- Repriced from gunjoh001's da3d43e5. The mixed cap 55 is obtained
-- before this interpolation by the direct leading-coefficient count.
-- 352536 * 55 exceptional labels cost at most 19390000 per unit q.
import ProximityPrize.SubmissionBinaryLower.BetaKernelGroupedAlphabetPrice
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalNativeResultant6407

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410GroupedAlphabet

open B6407GradedTailInterpolation B6407GroupedTail
open B6407GradedTailPrice (sum6)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2400000

abbrev mG : ℕ := 12372
abbrev sG : ℕ := 1788
abbrev dG : ℕ := 17753
abbrev WG : ℕ := 18616101767
abbrev seedG (q : ℕ) : ℕ := 275000000 * q

def ordinaryG (q k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (k - j) * (seedG q + 1 - q * j)

def colsG (q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (dG + 1), (WG + 1 - 1048575 * j) * (seedG q + 1 - q * j)

def tailFeeG (q : ℕ) : ℕ :=
  1599366 * (2 * (seedG q + 1) + 55 * q * (dG + 1))

theorem select {I : Type*} [DecidableEq I] (E₀ F₀ B₀ : Finset I)
    (big : 352536 ≤ 2*E₀.card+F₀.card+6*B₀.card) :
    ∃ (E F B : Finset I) (half : ℕ), E⊆E₀ ∧ F⊆F₀ ∧ B⊆B₀ ∧
      F.card=2*half ∧
      ((E.card+half+3*B.card=176268) ∨ (E.card=0 ∧ half=0 ∧ B.card=58756)) := by
  by_cases hB : 58756 ≤ B₀.card
  · obtain ⟨B, bs, bc⟩ := Finset.exists_subset_card_eq hB
    exact ⟨∅, ∅, B, 0, Finset.empty_subset _, Finset.empty_subset _, bs, rfl, Or.inr ⟨rfl, rfl, bc⟩⟩
  · let b := B₀.card
    let e := min E₀.card (176268-3*b)
    let h := 176268-3*b-e
    have f : 2*h≤F₀.card := by
      unfold h e b
      omega
    obtain ⟨E,es,ec⟩ := Finset.exists_subset_card_eq (min_le_left E₀.card (176268-3*b))
    obtain ⟨F,fs,fc⟩ := Finset.exists_subset_card_eq f
    refine ⟨E,F,B₀,h,es,fs,subset_rfl,fc,Or.inl ?_⟩
    rw [ec]
    unfold h e b
    omega

def tailDepth {I : Type*} [DecidableEq I] (E : Finset I) (i : I) : ℕ :=
  if i∈E then 1788 else 894

def degreeCap {I : Type*} [DecidableEq I] (E : Finset I) (i : I) : ℕ :=
  if i∈E then 2 else 4

def primary {I : Type*} [DecidableEq I] (E F B : Finset I) (i : I) : ℕ :=
  mG+(if i∈E∪F then tailDepth E i else 0)+(if i∈B then 5364 else 0)

private theorem full_sum : (∑ l : Fin 1788, (1788-l.val))=1599366 := by decide +kernel

private theorem half_sum : (∑ l : Fin 894, (894-l.val))=400065 := by decide +kernel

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
    (colsG q : ℤ) = 45446014826187630455064*(q:ℤ)-165261791306997*(q-1) := by
  have w (j : ℕ) (h : j<dG+1) : 1048575*j≤WG+1 := by unfold dG WG at *; omega
  have fit (j : ℕ) (h : j<dG+1) : q*j≤seedG q+1 := by unfold dG seedG at *; rcases hq with rfl|rfl <;> omega
  have a := sum6 (dG+1) (WG+1) 1048575 (seedG q+1) q w fit
  change 6*(colsG q:ℤ)=_ at a
  generalize (colsG q : ℤ)=v at a ⊢
  rcases hq with rfl|rfl <;> norm_num [dG,WG,seedG] at a ⊢ <;> omega

private theorem base_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q mG : ℤ)=21048013403657632*(q:ℤ)-76539378*(q-1) :=
  ord_exact q mG hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,seedG])

private theorem middle_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q 13266 : ℤ)=24199614006284706*(q:ℤ)-88000011*(q-1) :=
  ord_exact q 13266 hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [seedG])

private theorem exc_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q (mG+sG) : ℤ)=27570993907046240*(q:ℤ)-100259880*(q-1) :=
  ord_exact q (mG+sG) hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,sG,seedG])

private theorem forced_order (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryG q (mG+3*sG) : ℤ)=43254292201097296*(q:ℤ)-157291716*(q-1) :=
  ord_exact q (mG+3*sG) hq (by decide) _ (by rcases hq with rfl|rfl <;> norm_num [mG,sG,seedG])

private theorem original_fee (q : ℕ) :
    tailCost (seedG q) dG (55*q) 2 1788=tailFeeG q := by
  unfold tailCost tailFeeG
  rw [full_sum]

theorem paired_cost (q : ℕ) (hq : q=1 ∨ q=2) :
    2*(ordinaryG q 13266+tailCost (seedG q) dG (55*q) 4 894) ≤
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
    (charge : e+3*b=176268 ∨ (e=0 ∧ b=58756)) :
    (2097152-e-b)*ordinaryG q mG+e*(ordinaryG q (mG+sG)+tailFeeG q)+b*ordinaryG q (mG+3*sG) < colsG q := by
  apply Int.ofNat_lt.mp
  have hsub : ((2097152-e-b:ℕ):ℤ) = (2097152:ℤ) - (e:ℤ) - (b:ℤ) := by omega
  have hb0 : (0:ℤ) ≤ (b:ℤ) := by positivity
  have he0 : (0:ℤ) ≤ (e:ℤ) := by positivity
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hsub, base_order q hq, exc_order q hq, forced_order q hq, cols_exact q hq]
  unfold tailFeeG
  rcases charge with hch | ⟨rfl, rfl⟩
  · have hchZ : (e:ℤ) + 3*(b:ℤ) = 176268 := by exact_mod_cast hch
    rcases hq with rfl|rfl <;> norm_num [seedG,dG] <;> linarith only [hchZ, hb0, he0]
  · rcases hq with rfl|rfl <;> norm_num [seedG,dG]

theorem source_size (q : ℕ) :
    Fintype.card (B6407GradedTailSource.Columns 1048575 q WG (seedG q) dG)=colsG q := by
  rw [B6407GradedTailSource.column_count,colsG]
  apply Finset.sum_congr rfl
  intro j hj
  have jcap : j≤17753 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a : 1048575*j≤WG := by change 1048575*j≤18616101767; omega
  have b : q*j≤seedG q := by
    unfold seedG
    rw [Nat.mul_comm 275000000 q]
    exact Nat.mul_le_mul_left q (by omega)
  rw [show WG-1048575*j+1=WG+1-1048575*j by omega,
    show seedG q-q*j+1=seedG q+1-q*j by omega]

private theorem primary_fee {I : Type*} [DecidableEq I] [Fintype I] (domain : Fintype.card I=2097152)
    (q : ℕ) (E F B : Finset I) (ef : Disjoint E F) (eb : Disjoint E B) (fb : Disjoint F B) :
    Fintype.card (OrdRows (primary E F B) q (seedG q))=
      (2097152-E.card-F.card-B.card)*ordinaryG q mG+E.card*ordinaryG q (mG+sG)+
        F.card*ordinaryG q 13266+B.card*ordinaryG q (mG+3*sG) := by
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
      rw [Nat.mul_comm 275000000 q]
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
  have af : (∑ i∈F,ordinaryG q (primary E F B i))=F.card*ordinaryG q 13266 := by
    rw [show F.card*ordinaryG q 13266=∑ _i∈F,ordinaryG q 13266 by simp [nsmul_eq_mul]]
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
    (charge : (E.card+half+3*B.card=176268) ∨ (E.card=0 ∧ half=0 ∧ B.card=58756)) :
    Fintype.card (OrdRows (primary E F B) q (seedG q))+
      (∑ i∈E∪F,tailCost (seedG q) dG (55*q) (degreeCap E i) (tailDepth E i)) <
        Fintype.card (B6407GradedTailSource.Columns 1048575 q WG (seedG q) dG) := by
  rw [source_size,primary_fee domain q E F B ef eb fb,Finset.sum_union ef]
  have ae : (∑ i∈E,tailCost (seedG q) dG (55*q) (degreeCap E i) (tailDepth E i))=
      E.card*tailFeeG q := by
    rw [show E.card*tailFeeG q=∑ _i∈E,tailFeeG q by simp [nsmul_eq_mul]]
    apply Finset.sum_congr rfl
    intro i hi
    simpa [degreeCap,tailDepth,hi] using original_fee q
  have af : (∑ i∈F,tailCost (seedG q) dG (55*q) (degreeCap E i) (tailDepth E i))=
      F.card*tailCost (seedG q) dG (55*q) 4 894 := by
    rw [show F.card*tailCost (seedG q) dG (55*q) 4 894=
      ∑ _i∈F,tailCost (seedG q) dG (55*q) 4 894 by simp [nsmul_eq_mul]]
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


end ProximityPrize.SubmissionBinaryLower.B6410GroupedAlphabet
namespace ProximityPrize.SubmissionBinaryLower.B6410GroupedAlphabet

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402HardFactor B6407NativeLabelAssembly
open B6407HybridP64 (A)
open B6407HybridP64 (BadOn6407 linePow eval_linePow)
open B6407GroupedTail B6407LabelFibre
open B6407GradedTailBox (InBox)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 6300

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def twiceCharge {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(B6407LabelAlphabet.exceptions f).card + (B6407BetaMarked.finiteOnes f).card +
    6*(B6407LabelAlphabet.forced f).card

abbrev ticketPrice (q : ℕ) : ℕ := 4114000000000000000*q

private def witnessGT (q : ℕ) : B6407IntFarkas.CapWitness :=
  ⟨true,1465,10831065610,110,89,430558,14956419775,(if q=1 then 12297653231 else 21662273248),0,0⟩

private theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 6186 dG WG 315167184 q (seedG q) (ticketPrice q) (witnessGT q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem labels_of_large_charge {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤55*q) (big : 352536≤twiceCharge f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card≤4114000000019390000*q := by
  classical
  obtain ⟨E,F,B,half,sE,sF,sB,cF,charge⟩ :=
    select (B6407LabelAlphabet.exceptions f) (B6407BetaMarked.finiteOnes f)
      (B6407LabelAlphabet.forced f) big
  have two (i : I) (hi : i∈E) : f.k i=2 := (Finset.mem_filter.mp (sE hi)).2.1
  have eex (i : I) (hi : i∈E) : exceptional f i := (Finset.mem_filter.mp (sE hi)).2.2
  have one (i : I) (hi : i∈F) : f.k i=1 ∧ exceptional f i := by
    have p := sF hi
    change i∈Finset.univ.filter (fun j => f.k j=1 ∧ exceptional f j) at p
    exact (Finset.mem_filter.mp p).2
  have three (i : I) (hi : i∈B) : f.k i=3 := (Finset.mem_filter.mp (sB hi)).2
  have bex (i : I) (hi : i∈B) : exceptional f i := order_three_exceptional f i (three i hi)
  have ef : Disjoint E F := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (2:ℕ)≠1) ((two i e).symm.trans (one i h).1)
  have eb : Disjoint E B := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (2:ℕ)≠3) ((two i e).symm.trans (three i h))
  have fb : Disjoint F B := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (1:ℕ)≠3) ((one i e).1.symm.trans (three i h))
  let tails := E∪F
  have tex (i : I) (hi : i∈tails) : exceptional f i :=
    (Finset.mem_union.mp hi).elim (eex i) (fun h => (one i h).2)
  choose tail tdegree tlead tform twitness using fun i : tails => ordinate_alternative f i.1 (tex i.1 i.2)
  let Tfun (i : I) : Polynomial K[X] := if h : i∈tails then tail ⟨i,h⟩ else 1
  have lookup (i : I) (h : i∈tails) : Tfun i=tail ⟨i,h⟩ := dite_eq_left h
  have tn (i : I) (hi : i∈tails) : Tfun i≠0 := by
    rw [lookup i hi]
    apply leadingCoeff_ne_zero.mp
    rw [tlead ⟨i,hi⟩]
    exact leading_ne f i (tex i hi)
  have tb (i : I) (hi : i∈tails) : InBox (Tfun i) (degreeCap E i) (55*q) := by
    rw [lookup i hi]
    refine ⟨?_,tail_seed_cap f i height (tex i hi) _ (tform ⟨i,hi⟩)⟩
    by_cases e : i∈E
    · simpa [degreeCap,e,two i e] using tdegree ⟨i,hi⟩
    · have ff : i∈F := (Finset.mem_union.mp hi).resolve_left e
      simpa [degreeCap,e,(one i ff).1] using tdegree ⟨i,hi⟩
  have seedRoom : q*dG≤seedG q := Nat.mul_le_mul_left q (by decide : dG≤275000000) |>.trans_eq (Nat.mul_comm q 275000000)
  have width (i : I) (_ : i∈tails) : degreeCap E i*tailDepth E i≤dG := by
    unfold degreeCap tailDepth
    split_ifs <;> decide
  have heightRoom (i : I) (_ : i∈tails) : 55*q*tailDepth E i≤seedG q := by
    unfold tailDepth
    rcases hq with rfl|rfl <;> split_ifs <;> decide +kernel
  have fee := dimension BinaryLargeGap.index_card q hq E F B ef eb fb half cF charge
  obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩ :=
    interpolate BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le _ _ _) (primary E F B) tails Tfun
      (degreeCap E) (tailDepth E) tn tb (by decide : 1048575*dG≤WG) seedRoom width heightRoom fee
  let sites := tails∪B
  let Sbad := sites.biUnion fun i => S.filter fun z => (leading f i).eval z=0
  let good := S\Sbad
  have Sbad_count : Sbad.card≤352536*(55*q) := by
    have site (i : I) (hi : i∈sites) : exceptional f i :=
      (Finset.mem_union.mp hi).elim (tex i) (bex i)
    have bound := seed_union_bound f height sites site S
    have c := (Finset.card_union_le tails B).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
    have d : sites.card≤352536 := c.trans (by rcases charge with h | ⟨he, hh, hb⟩ <;> omega)
    exact bound.trans (Nat.mul_le_mul_right _ d)
  have back {z : K} (h : z∈good) : z∈S := (Finset.mem_sdiff.mp h).1
  have safe (z : K) (h : z∈good) (i : I) (hi : i∈sites) : (leading f i).eval z≠0 := by
    intro hz
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨back h,hz⟩⟩)
  have fit (z : K) (hz : z∈S) (i : I) :
      i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
    rw [eval_linePow]
    exact agree z hz i
  have tailLoad : 1788*176268 ≤ (∑ i∈tails,tailDepth E i)+5364*B.card := by
    change 1788*176268 ≤ (∑ i∈E∪F,tailDepth E i)+5364*B.card
    rw [Finset.sum_union ef]
    have ee : (∑ i∈E,tailDepth E i)=1788*E.card := by
      rw [show 1788*E.card=∑ _i∈E,1788 by simp [nsmul_eq_mul,Nat.mul_comm]]
      exact Finset.sum_congr rfl fun i h => by simp [tailDepth,h]
    have ff : (∑ i∈F,tailDepth E i)=894*F.card := by
      rw [show 894*F.card=∑ _i∈F,894 by simp [nsmul_eq_mul,Nat.mul_comm]]
      apply Finset.sum_congr rfl
      intro i hi
      have n : i∉E := fun h => Finset.disjoint_left.mp ef h hi
      simp [tailDepth,n]
    rw [ee,ff]
    clear * - charge cF
    rcases charge with h | ⟨he, hh, hb⟩ <;> omega
  have roots (z : K) (hz : z∈good) : BCHKSSubstitutionVanish.triEval G z (P z)=0 := by
    have bfit : B⊆Az z := by
      intro i hi
      apply (fit z (back hz) i).mpr
      rw [eval_linePow]
      exact order_three_fits f i (three i hi) z (safe z hz i (Finset.mem_union_right _ hi))
        (P z) (van z (back hz))
    have miss (i : I) (hi : i∈tails) (no : i∉Az z) :
        ((Tfun i).map (evalRingHom z)).eval ((P z).eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0 := by
      rw [lookup i hi,eval_linePow]
      rcases (twitness ⟨i,hi⟩ z (safe z hz i (Finset.mem_union_left _ hi))).2 (P z) (van z (back hz)) with matchFit|bad
      · exact False.elim (no ((fit z (back hz) i).mpr (by rw [eval_linePow]; exact matchFit)))
      · exact bad
    have load : WG<mG*(Az z).card+(∑ i∈tails,tailDepth E i)+5364*B.card := by
      have n : A≤(Az z).card := many z (back hz)
      rw [add_assoc]
      exact (by decide : WG<mG*A+1788*176268).trans_le
        (Nat.add_le_add (Nat.mul_le_mul_left mG n) tailLoad)
    exact capture BinaryIRSProfile.domain (linePow u₀ u₁ q) G z (P z)
      mG 5364 WG (Az z) tails B bfit Tfun (tailDepth E)
      (fun i hi => (fit z (back hz) i).mp hi) Gord Gjet miss (Gspace z (P z) (deg z (back hz))) load
  have deficit (z : K) (hz : z∈good) :
      (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)-
        (∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(6186:ℤ)*((Az z).card-1479222)≤315167184 := by
    have lo_each (i : I) (_ : i∈Az z) : (12372:ℤ)≤(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ) := by
      have h1 : mG≤primary E F B i := by unfold primary; omega
      have h2 := (P64LineOrder.ordGE_iff Gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (primary E F B i)).mp (Gord i)
      exact_mod_cast h1.trans h2
    have hsum : (Az z).card*(12372:ℤ)≤∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ) := by
      calc (Az z).card*(12372:ℤ)=∑ _i∈Az z,(12372:ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum lo_each
    have hwt : (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)≤(18616101767:ℤ) := by exact_mod_cast Gwt
    linarith only [hsum,hwt]
  have covered : S⊆good∪Sbad := by
    intro z hz
    by_cases hb : z∈Sbad
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hb⟩)
  have pay := B6407CapSound.priced_labels u₀ u₁ 6186 dG (seedG q) WG 315167184 q
    (ticketPrice q) (witnessGT q) hq (priced q hq) G Gn Gwt Gd Gz good P Az
    (fun z hz => deg z (back hz)) roots (fun z hz => many z (back hz))
    (fun z hz => agree z (back hz)) (fun z hz => bad z (back hz)) deficit
  have goodBound : good.card≤ticketPrice q := by exact_mod_cast pay
  have bound := (Finset.card_le_card covered).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add goodBound Sbad_count))
  unfold ticketPrice at bound
  omega

theorem labels_or_small {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤55*q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card≤4114000000019390000*q ∨ twiceCharge f≤352535 := by
  by_cases large : 352536≤twiceCharge f
  · exact Or.inl (labels_of_large_charge hq f height large S P Az deg van many agree bad)
  · exact Or.inr (by omega)

end ProximityPrize.SubmissionBinaryLower.B6410GroupedAlphabet
