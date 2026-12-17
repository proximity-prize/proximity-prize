import ProximityPrize.SubmissionLower.Budget97
import ProximityPrize.SubmissionLower.Budget95B
import ProximityPrize.SubmissionLower.Tail95Block
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 32000

namespace Koala6979.Tail95
noncomputable section
open K1_13 (Shape)
open Proof08

/-- The extra horizontal budget for the quotient can be retained since
    the leading coefficient of the divisor occurs in every product. -/
def bill (b j B J:ℕ) : ℕ :=
  if j=13 then Jet91.Polar97.bill B J else if j=12 then Jet91.Polar95.bill b B J else Jet91.Polar95B.bill b B J

def fee (_b _j:ℕ):ℕ:=1920*204000000000000000

def full (b j:ℕ):=bill b j 32160 13920
def moving (b j:ℕ):=bill b j (min b 20) j
def order (b j:ℕ):=bill b j (max b j) (max j 11)
def room (b j:ℕ):=fee b j - order b j
def step (b j:ℕ):=room b j - moving b j

def force (b j k:ℕ):ℕ:=
  if full b j ≤ (k-3)*room b j then ((k-3)*room b j - full b j) / step b j + 1 else 0

def Hot (b j:ℕ):Prop :=
  b=32 ∧ j=9 ∨ b=33 ∧ j=9 ∨ b=28 ∧ j=10 ∨ b=29 ∧ j=10 ∨ b=30 ∧ j=10 ∨ b=22 ∧ j=11 ∨ b=23 ∧ j=11 ∨ b=24 ∧ j=11 ∨ b=25 ∧ j=11 ∨ b=17 ∧ j=12 ∨ b=18 ∧ j=12 ∨ b=19 ∧ j=12 ∨ b=20 ∧ j=12 ∨ b=11 ∧ j=13 ∨ b=12 ∧ j=13 ∨ b=13 ∧ j=13

theorem limits {b j:ℕ} (h:Hot b j) :
    11≤b ∧ b≤33 ∧ 9≤j ∧ j≤13 ∧ 0<step b j ∧ order b j + moving b j < fee b j ∧
    13920/j * moving b j < full b j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem loss {b j k a:ℕ} (h:Hot b j) (hj:a*j≤13920) (ha:a<force b j k) :
    a<k-3 ∧ full b j - a*moving b j + (k-3-a)*order b j ≤ (k-3-a)*fee b j:=by
  obtain ⟨_,_,hj₀,_,hpos,hex,hfull⟩:=limits h
  have hh:a*moving b j<full b j:=(Nat.mul_le_mul_right _
    ((Nat.le_div_iff_mul_le (by omega:0<j)).mpr hj)).trans_lt hfull
  unfold force at ha
  split at ha
  case isFalse=>omega
  have hr:= (Nat.le_div_iff_mul_le hpos).mp (Nat.le_of_lt_succ ha)
  have he:step b j+moving b j=room b j:=by unfold step room;omega
  have hm:=congrArg (fun x=>a*x) he
  simp only [Nat.mul_add] at hm
  have h₁:a*room b j<(k-3)*room b j:=by omega
  have h₂:a<k-3:=lt_of_not_ge fun hn=>h₁.not_ge (Nat.mul_le_mul_right _ hn)
  refine ⟨h₂,?_⟩
  have eq:room b j+order b j=fee b j:=by unfold room;omega
  have pay:=congrArg (fun x=>(k-3-a)*x) eq
  simp only [Nat.mul_add] at pay
  have diff:=Nat.sub_mul (k-3) a (room b j)
  omega

theorem bill_diff {b j a:ℕ} (hb:a*b≤32160) (hj:a*j≤13920) :
    bill b j (32160-a*min b 20) (13920-a*j) = full b j - a*moving b j:=by
  have h₁:= (Nat.mul_le_mul_left a (min_le_left b 20)).trans hb
  unfold full moving bill
  split_ifs
  all_goals
    simp only [Jet91.Polar97.bill,Jet91.Polar95.bill,Jet91.Polar95B.bill]
    apply Nat.eq_sub_of_add_eq
    rw [mul_add a]
    rw [add_add_add_comm, mul_left_comm a, mul_left_comm a,
      ← mul_add,← mul_add,Nat.sub_add_cancel h₁,Nat.sub_add_cancel hj]

theorem late {b j:ℕ} (h:Hot b j) : 13920 < force b j 1561*j:=by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem obsolete {b j k:ℕ} (h:Hot b j) (hk:1560<k) : 13920 < force b j k*j:=by
  have hh:force b j 1561≤force b j k:=by
    have le:=Nat.mul_le_mul_right (room b j) (show 1561-3≤k-3 by omega)
    unfold force
    split
    · rename_i h₁
      rw [if_pos (h₁.trans le)]
      exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right le _))
    exact Nat.zero_le _
  exact (late h).trans_le (Nat.mul_le_mul_right _ hh)

theorem impossible {b j:ℕ} (h:Hot b j) (hn:¬(b=22 ∧ j=11)) : total95 b j (force b j) 1560 < Part28.mass:=by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | exact (hn ⟨rfl,rfl⟩).elim | decide +kernel

end
end Koala6979.Tail95

