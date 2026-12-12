import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallBudget6407
import ProximityPrize.SubmissionBinaryLower.OrdinaryFamilyTickets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GateOrdinary

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6407Table4Common B6407NativeLabelAssembly
open B6407GradedTailSource B6407GradedTailInterpolation
open BCHKSSubstitutionVanish P64LineOrder
open B6401FactorBound (G_val)
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def count (k : I→ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => k i=j).card

def DeterminantGate {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  3*f.WF-8*wY+1<2*(∑ i : I,KerD45Data.detOrd (f.k i))

def FourthGate {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  7*f.WF+2097152+8<8*(count f.k 2+count f.k 3)+23*wY + min (8*count f.k 3) (f.WF-5242874)

theorem sum_by_k {I₀ : Type*} [DecidableEq I₀] (s : Finset I₀) (k : I₀→ℕ)
    (cap : ∀ i,k i≤3) (p : ℕ→ℕ) :
    (∑ i∈s,p (k i))=
      (s.filter fun i => k i=0).card*p 0+(s.filter fun i => k i=1).card*p 1+
      (s.filter fun i => k i=2).card*p 2+(s.filter fun i => k i=3).card*p 3 := by
  have split (i : I₀) : p (k i)=(if k i=0 then p 0 else 0)+(if k i=1 then p 1 else 0)+
      (if k i=2 then p 2 else 0)+(if k i=3 then p 3 else 0) := by
    have v := cap i
    have vv : k i=0 ∨ k i=1 ∨ k i=2 ∨ k i=3 := by omega
    rcases vv with h|h|h|h <;> simp [h]
  simp only [split,Finset.sum_add_distrib]
  simp [Finset.sum_ite,nsmul_eq_mul]

private theorem filter_card {J₀ : Type*} (s : Finset J₀) (p q : J₀→Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ i,p i↔q i) :
    (s.filter p).card=(s.filter q).card := by
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,h i]

theorem same_counts {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (kcap : ∀ i,f.k i≤3) :
    d.D.n0=count f.k 0 ∧ d.D.n1=count f.k 1 ∧ d.D.n2=count f.k 2 ∧ d.D.n3=count f.k 3 := by
  have fx (i : I) : d.D.k i=f.k i := congrFun d.orders i
  unfold KerD45Data.n0 KerD45Data.n1 KerD45Data.n2 KerD45Data.n3 count
  refine ⟨filter_card _ _ _ (fun i => by rw [fx i]),
    filter_card _ _ _ (fun i => by rw [fx i]),filter_card _ _ _ (fun i => by rw [fx i]),
    filter_card _ _ _ (fun i => by rw [fx i]; have h := kcap i; omega)⟩

theorem forced_a3 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (kcap : ∀ i,f.k i≤3) :
    d.D.a3=d.D.n3 := by
  have cap (i : I) : d.D.k i≤3 := by rw [d.orders]; exact kcap i
  unfold KerD45Data.a3 KerD45Data.n3
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨d.forcedFits i (by have e := cap i; omega),h⟩⟩

theorem fit_counts_sum {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (kcap : ∀ i,f.k i≤3)
    (m : ℕ→ℕ) :
    (∑ i∈Az,m (f.k i))=d.D.a0*m 0+d.D.a1*m 1+d.D.a2*m 2+d.D.n3*m 3 := by
  have cap (i : I) : d.D.k i≤3 := by rw [d.orders]; exact kcap i
  have z3 := forced_a3 d kcap
  have eq3 : (d.D.Az.filter (fun i => d.D.k i=3)).card=d.D.a3 := by
    unfold KerD45Data.a3
    exact filter_card _ _ _ (fun i => by have h := cap i; omega)
  have e : (∑ i∈Az,m (f.k i))=∑ i∈d.D.Az,m (d.D.k i) :=
    congrArg₂ (fun (S : Finset I) (k : I→ℕ) => ∑ i∈S,m (k i)) d.fitSet.symm d.orders.symm
  have eq0 : (d.D.Az.filter (fun i => d.D.k i=0)).card=d.D.a0 := by
    unfold KerD45Data.a0
    exact filter_card _ _ _ (fun _ => Iff.rfl)
  have eq1 : (d.D.Az.filter (fun i => d.D.k i=1)).card=d.D.a1 := by
    unfold KerD45Data.a1
    exact filter_card _ _ _ (fun _ => Iff.rfl)
  have eq2 : (d.D.Az.filter (fun i => d.D.k i=2)).card=d.D.a2 := by
    unfold KerD45Data.a2
    exact filter_card _ _ _ (fun _ => Iff.rfl)
  rw [e,sum_by_k d.D.Az d.D.k cap m,eq0,eq1,eq2,eq3,z3]

theorem determinant_sum (k : I→ℕ) (cap : ∀ i,k i≤3) :
    (∑ i : I,KerD45Data.detOrd (k i))=count k 2*2+count k 3*5 := by
  have h := sum_by_k (Finset.univ : Finset I) k cap KerD45Data.detOrd
  have e0 : KerD45Data.detOrd 0=0 := by decide
  have e1 : KerD45Data.detOrd 1=0 := by decide
  have e2 : KerD45Data.detOrd 2=2 := by decide
  have e3 : KerD45Data.detOrd 3=5 := by decide
  simpa only [count,e0,e1,e2,e3,Nat.mul_zero,Nat.zero_add] using h

end ProximityPrize.SubmissionBinaryLower.B6407GateOrdinary
