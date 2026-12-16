import ProximityPrize.SubmissionBinaryLower.PackOfFourthGram47
import ProximityPrize.SubmissionBinaryLower.FourthCubicPrice49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthOverlay47

-- Source unit FourthSphere47.lean
section UnitOfFourthSphere47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℤ)

def phi (x:ℤ) := x^3+6750000000000*x^2-4*2250000000000^3
def top : ℤ := 8000000000000000*(8004500000000000)^2

theorem phi_eq (x:ℤ) : phi x=(x-2250000000000)*(x+4500000000000)^2 := by
  unfold phi
  ring

theorem phi_upper (diag:∀i∈S,gram Q f i i≤8000000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ gram Q f i j≤2250000000000) :
    (∑i∈S,∑j∈S,phi (gram Q f i j)) ≤ (S.card:ℤ)*top := by
  have hp (i:I) (hi:i∈S) : (∑j∈S,phi (gram Q f i j))≤ top := by
    calc
      _ ≤ ∑j∈S,if i=j then top else 0 := by
        refine Finset.sum_le_sum fun j hj=>?_
        rw [phi_eq]
        split_ifs with h
        · subst j
          have a := diag i hi
          have b := gram_nonneg Q f i
          refine mul_le_mul ?_ ?_ (sq_nonneg _) (by decide)
          · omega
          · exact pow_le_pow_left₀ (by omega) (by omega) _
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair _ hi _ hj h)) (sq_nonneg _)
      _ = top := by simp [hi]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hp

theorem cardinal (T:Finset J) (sub:T⊆Q) (size:T.card≤2097152)
    (lower:∀i∈S,4000000000000000≤ gram T f i i)
    (diag:∀i∈S,gram Q f i i≤8000000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ gram Q f i j≤2250000000000) :
    S.card≤90000000000 := by
  have u := phi_upper S Q f diag pair
  simp only [phi,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,top] at u
  have c := cube S Q f
  have q := square S Q f T sub size lower
  by_contra fail
  have nn : (90000000000:ℤ)*(S.card:ℤ)<(S.card:ℤ)^2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_right (by omega) (by omega)
  have n : (0:ℤ)<(S.card:ℤ) := by omega
  linarith only [u,c,q,nn,n]

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthSphere47

-- Source unit FourthCoord47.lean
section UnitOfFourthCoord47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

abbrev Coord (L:Type*) := Σ _ : Option L, List L

noncomputable def read (P:L[X]) (k:Option L) : L[X] :=
  match k with
  | none => reflect 1048575 P
  | some z => taylor z P

def earned (P:L[X]) (k:Coord L) : Prop := keyMatches k.2 (read P k.1)

variable (s:Finset (Option L)) (d:Option L→ Deck L)

noncomputable def active : Finset (Coord L) := s.sigma fun k=>(d k).keys

noncomputable def value (P:L[X]) (k:Coord L) : ℤ :=
  (if earned P k then 100000 else 0)-((d k.1).wt k.2:ℤ)

noncomputable def shared (P Q:L[X]) : Finset (Coord L) :=
  (active s d).filter fun k=>earned P k ∧ earned Q k

noncomputable def bank := ∑k∈s,(d k).cost
noncomputable def gain (P:L[X]) := ∑k∈s,(d k).reward (read P k)
noncomputable def hits (P:L[X]) := ∑k∈s,(d k).count (read P k)



end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthCoord47

-- Source unit FourthCoordGram47.lean
section UnitOfFourthCoordGram47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

variable (s:Finset (Option L)) (d:Option L→ Deck L)



end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthCoordGram47

-- Source unit FourthCell47.lean
section UnitOfFourthCell47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

noncomputable def flag (p:Prop) := if p then (1:ℕ) else 0
noncomputable def exceptional (D:KerD45Data) (i:I) := flag (D.k i=2 ∧ a D i=0)
noncomputable def one (D:KerD45Data) (i:I) := flag (D.k i=1)
noncomputable def zero (D:KerD45Data) (i:I) := flag (D.k i=0)
noncomputable def three (D:KerD45Data) (i:I) := flag (3≤ D.k i)
noncomputable def hit (D:KerD45Data) (P:L[X]) (i:I) := flag (P.eval (x i)=y D i)
noncomputable def fits (D:KerD45Data) (P:L[X]) := Finset.univ.filter fun i=>P.eval (x i)=y D i
noncomputable def regular (D:KerD45Data) := Finset.univ.filter fun i=>D.k i=2
noncomputable abbrev resultant47 (D:KerD45Data) := resultant (f D) (h D) 5 4

def Member (D:KerD45Data) (P:L[X]) : Prop :=
  P.natDegree≤1048575 ∧ (h D).eval P≠0 ∧ (f D).eval P=(h D).eval P*P.derivative

structure Cell (D:KerD45Data) (i:I) (d:Deck L) (c:ℕ) : Prop where
  spend : d.cost+3104700318*zero D i+1214000000*one D i ≤
    9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+
      200000*c
  mark : i∈regular D → [y D i]∈d.keys ∧ d.wt [y D i]=70531
  earn : ∀ P:L[X], Member D P → rootMultiplicity (x i) ((h D).eval P) ≤ H D →
    9425*rootMultiplicity (x i) ((h D).eval P)+42256*hit D P i+10619*three D i+c ≤
      d.reward (taylor (x i) P) ∧
    d.count (taylor (x i) P)+2*hit D P i ≤
      rootMultiplicity (x i) ((h D).eval P)+4*(zero D i+one D i)







end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthCell47

-- Source unit FourthCellSums47.lean
section UnitOfFourthCellSums47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

noncomputable abbrev err (D:KerD45Data) := ∑i,exceptional D i

structure Area (D:KerD45Data) : Prop where
  low : D.n0+D.n1≤9300
  high : D.n3≤5700
  exc : D.n0+D.n1+D.n3≤15000
  cap : H D≤4510000
  ok : 325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-
     1214000000*(D.n1:ℤ)+1302626789*(D.n3:ℤ)+7000000*(D.n0+D.n1+D.n3)+8451200000*160≤2560000000000
  dense : H D+6*(D.n0+D.n1)≤4717000

theorem flag_sum (p:I→ Prop) [DecidablePred p] : (∑i,flag (p i))=(Finset.univ.filter p).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums0 (D:KerD45Data) : (∑i,zero D i)=D.n0 := by
  unfold KerD45Data.n0 zero
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums1 (D:KerD45Data) : (∑i,one D i)=D.n1 := by
  unfold KerD45Data.n1 one
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums3 (D:KerD45Data) : (∑i,three D i)=D.n3 := by
  unfold KerD45Data.n3 three
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sumsH (D:KerD45Data) (P:L[X]) : (∑i,hit D P i)=(fits D P).card := flag_sum _

theorem sumsR (D:KerD45Data) :
    (regular D).card + D.n0+D.n1+D.n3=2097152 := by
  rw [←sums0,←sums1,←sums3,regular,←flag_sum]
  simp only [←Finset.sum_add_distrib]
  calc
    _ = ∑_i:I,(1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold zero one three flag
      split_ifs <;> omega
    _ = _ := by simp [BinaryIRSProfile.card_index]

theorem reg_card (ar:Area D) : 2082152 ≤ (regular D).card ∧ (regular D).card≤2097152 := by
  have := sumsR D
  obtain ⟨l,h,e,_⟩:=ar
  omega

theorem cell_cost47 (d:I→ Deck L) (c:I→ℕ) (u:∀i,Cell D i (d i) (c i)) :
    (∑i,(d i).cost)+3104700318*D.n0+1214000000*D.n1 ≤
    9425^2*(∑i,rootMultiplicity (x i) (resultant47 D))+3997485086*2097152+3426426789*D.n3+
      200000*∑i,c i := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(u i).spend)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,Finset.sum_const,
    Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at h
  rw [Nat.mul_comm 3997485086 2097152]
  exact h

theorem member_cap (ct:ChartNative47 D) (P:L[X]) (m:Member D P) :
    ((h D).eval P).natDegree≤ H D :=
  eval_degree_le_of_cap 1048575 _ _ _ m.1 ct.hw

theorem mult_cap (ct:ChartNative47 D) (P:L[X]) (m:Member D P) (z:L) :
    rootMultiplicity z ((h D).eval P) ≤ H D := by
  have ld := natDegree_le_of_dvd (pow_rootMultiplicity_dvd ((h D).eval P) z) m.2.1
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at ld
  exact ld.trans (member_cap ct P m)

theorem cell_gain47 (ct:ChartNative47 D) (d:I→ Deck L) (c:I→ℕ) (u:∀i,Cell D i (d i) (c i))
    (P:L[X]) (m:Member D P) :
    9425*(∑i,rootMultiplicity (x i) ((h D).eval P))+42256*(fits D P).card+10619*D.n3+(∑i,c i) ≤
      ∑i,(d i).reward (taylor (x i) P) ∧
    (∑i,(d i).count (taylor (x i) P))+2*(fits D P).card ≤
      (∑i,rootMultiplicity (x i) ((h D).eval P))+4*(D.n0+D.n1) := by
  have k (i:I):=(u i).earn P m (mult_cap ct P m _)
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(k i).1)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(k i).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,sumsH] at a b
  exact ⟨a,b⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthCellSums47
