import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
Explicit projection losses for the narrow source columns. The first
coordinate of a point in an ambient rectangle is the exponent of Y3.
The excluded domain uses (band offset, exponent of Y3, exponent of Y2,
excess over K), in that order.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace TaperDebit
open Finset

abbrev Quad := Σ _:ℕ, Σ _:ℕ, Σ _:ℕ, ℕ

def stripe (len v : ℕ) : Finset Quad :=
  (range len).sigma fun _ =>
    (range (v/2+1)).sigma fun d =>
      (range (v-2*d+1)).sigma fun c =>
        range (v-2*d+1-c)

def columns (v : ℕ) : ℕ :=
  ((v/2+1)*(v/2+2)*(4*(v/2)+3+6*(v%2)))/6

private theorem triangle (n : ℕ) :
    (∑ i ∈ range n,(n-i)) = (n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ',Nat.choose_succ_succ',Nat.choose_one_right]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [ih]
    exact Nat.add_comm _ _

private theorem formula (v : ℕ) :
    6*(∑ d ∈ range (v/2+1),(v-2*d+2).choose 2) =
      (v/2+1)*(v/2+2)*(4*(v/2)+3+6*(v%2)) := by
  induction v using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more v ih _ =>
    rw [show (v+2)/2=v/2+1 by omega,show (v+2)%2=v%2 by omega,sum_range_succ']
    simp only [show ∀ d:ℕ,v+2-2*(d+1)=v-2*d from fun d => by omega, mul_zero,Nat.sub_zero]
    rw [Nat.mul_add,ih,Nat.choose_two_right]
    have even : 2*((v+2+2)*(v+2+2-1)/2) = (v+2+2)*(v+2+2-1) := by
      have hz := Nat.add_one_mul_choose_eq (v+2+1) 1
      rw [Nat.choose_one_right,Nat.choose_two_right] at hz
      change (v+2+2)*(v+2+2-1) = ((v+2+2)*(v+2+2-1)/2)*2 at hz
      omega
    rw [show 6*((v+2+2)*(v+2+2-1)/2) = 3*((v+2+2)*(v+2+2-1)) by omega]
    generalize hq : v/2 = a
    generalize hr : v%2 = b
    have hv : v = 2*a+b := by omega
    have hb : b=0 ∨ b=1 := by omega
    rcases hb with rfl|rfl <;> rw [hv] <;>
      simp only [show ∀ x:ℕ,x+2+2-1=x+3 from fun x => by omega] <;> ring

theorem stripe_card (len v : ℕ) :
    (stripe len v).card = len*columns v := by
  have h : (∑ d ∈ range (v/2+1),(v-2*d+2).choose 2) = columns v := by
    unfold columns
    rw [← formula, Nat.mul_div_cancel_left _ (by decide : 0<6)]
  simp only [stripe,card_sigma,card_range,triangle,h,sum_const,smul_eq_mul]

def mark (T K delta : ℕ) (p : Quad) : Quad :=
  let i:=p.1
  let d:=p.2.1
  let c:=p.2.2.1
  let t:=p.2.2.2
  ⟨d,c,K+t-c-d,T+i-delta-(K+t)⟩

def removed (T U K delta y : ℕ) :=
  (stripe (U-T) (y-K)).image (mark T K delta)

theorem removed_card {T U K delta y : ℕ}
    (fit : y+delta ≤ T) (large : K ≤ y) (width : y ≤ 2*K) :
    (removed T U K delta y).card = (U-T)*columns (y-K) := by
  unfold removed
  rw [card_image_of_injOn, stripe_card]
  rintro ⟨i,d,c,t⟩ h ⟨i',d',c',t'⟩ h' e
  simp only [Finset.mem_coe,stripe,mem_sigma,mem_range] at h h'
  simp only [mark,Sigma.mk.injEq,heq_eq_eq] at e ⊢
  omega

theorem removed_mem {T U K delta y z a b c d : ℕ}
    (fit : y+delta ≤ T) (large : K ≤ y) (width : y ≤ 2*K) (top : (y-K)/2 ≤ z)
    (h : (⟨d,c,b,a⟩:Quad) ∈ removed T U K delta y) :
    T ≤ a+b+c+d+delta ∧ a+b+c+d+delta < U ∧
    K ≤ b+c+d ∧ b+2*c+3*d ≤ y ∧ d ≤ z := by
  obtain ⟨⟨i,f,g,t⟩,hs,eq⟩ := mem_image.mp h
  simp only [stripe,mem_sigma,mem_range] at hs
  simp only [mark,Sigma.mk.injEq,heq_eq_eq] at eq
  omega

end TaperDebit
