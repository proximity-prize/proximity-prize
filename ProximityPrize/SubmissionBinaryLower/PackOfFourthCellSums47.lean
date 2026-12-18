import ProximityPrize.SubmissionBinaryLower.FourthCubicPrice49
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
namespace Sphere47
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℤ)
def phi (x:ℤ) := x^3+6750000000000*x^2-4*2250000000000^3
theorem phi_eq (x:ℤ) : phi x=(x-2250000000000)*(x+4500000000000)^2 := by
 unfold phi
 ring
end Sphere47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace Sphere47
abbrev Coord (L:Type*) := Σ _ : Option L, List L
variable (s:Finset (Option L)) (d:Option L→ Deck L)
noncomputable def active : Finset (Coord L) := s.sigma fun k=>(d k).keys
end Sphere47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace Cubic49
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
end
end Cubic49
namespace Sphere47
variable (s:Finset (Option L)) (d:Option L→ Deck L)
end Sphere47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
section
noncomputable def flag (p:Prop) := if p then (1:ℕ) else 0
noncomputable def exceptional (D:KerD45Data) (i:I) := flag (D.k i=2 ∧ a D i=0)
noncomputable def one (D:KerD45Data) (i:I) := flag (D.k i=1)
noncomputable def zero (D:KerD45Data) (i:I) := flag (D.k i=0)
noncomputable def three (D:KerD45Data) (i:I) := flag (3≤ D.k i)
noncomputable def hit (D:KerD45Data) (P:L[X]) (i:I) := flag (P.eval (x i)=y D i)
noncomputable def regular (D:KerD45Data) := Finset.univ.filter fun i=>D.k i=2
noncomputable abbrev resultant47 (D:KerD45Data) := resultant (f D) (h D) 5 4
def Member (D:KerD45Data) (P:L[X]) : Prop :=
 P.natDegree≤1048575 ∧ (h D).eval P≠0 ∧ (f D).eval P=(h D).eval P*P.derivative
structure Cell (D:KerD45Data) (i:I) (d:Deck L) (c:ℕ) : Prop where
 spend : d.cost+3104700318*zero D i+1330000000*one D i ≤
  9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+
   200000*c
 mark : i∈regular D → [y D i]∈d.keys ∧ d.wt [y D i]=70531
 earn : ∀ P:L[X], Member D P → rootMultiplicity (x i) ((h D).eval P) ≤ H D →
  9425*rootMultiplicity (x i) ((h D).eval P)+42256*hit D P i+10619*three D i+c ≤
   d.reward (taylor (x i) P) ∧
  d.count (taylor (x i) P)+2*hit D P i ≤
   rootMultiplicity (x i) ((h D).eval P)+4*(zero D i+one D i)
end
section
noncomputable abbrev err (D:KerD45Data) := ∑i,exceptional D i
def Prices51 (D:KerD45Data):Prop:=
 ((∃s:KerD45Syzygy D,B6407NativePlace.GInput47 s) ∨
  2097163+11*(D.n3:ℤ)≤7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1)) ∧
 1000*(H D+4*(D.n0+D.n1))+500*D.n0≤4497965000+2690*(D.n0+D.n1+D.n3)
structure Area (D:KerD45Data) : Prop where
 low : D.n0+D.n1≤24350
 high : D.n3≤12812
 exc : D.n0+D.n1+D.n3≤24350
 cap : H D≤4513276
 ok : Prices51 D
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
theorem reg_card (ar:Area D) : 2072802 ≤ (regular D).card ∧ (regular D).card≤2097152 := by
 have := sumsR D
 obtain ⟨l,h,e,_⟩:=ar
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
