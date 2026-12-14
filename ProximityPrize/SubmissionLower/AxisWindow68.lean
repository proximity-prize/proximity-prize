import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.ClipBox

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Research6969.PhysicalWindow
open Fast Research6966 HelperWindowIntervals HelperWindowPrefix
open HelperAvoidance (debitAt)
open K1_14 (shapeSum)
open Finset

def axisSlots (v w seed k : ℕ) : ℕ :=
  (v+1-k*(seed/2))*(w+1-k*((seed+1)/2))

def axisCheck (b : Request) (w lo hi : ℕ) : Bool :=
  let v := b.shape.U / 2
  let size := Nat.mul (Nat.add v 1) (Nat.add w 1)
  Nat.blt
    (Nat.add (Nat.add (Nat.mul size b.bank.nodeRows)
      (Nat.mul (Nat.mul hi (Nat.add (Nat.add v w) 2)) b.bank.poleMoment))
      (boundG (axisSlots v w b.seed) b.shape.m b.shape.B b.shape.J b.reserve lo hi
        b.jet b.slope b.weight (limF b.shape.J w ((b.seed+1)/2))))
    (Nat.mul size (volF (Nat.sub (Nat.mul b.shape.m 179613) (Nat.mul (Nat.mul 2 hi) b.reserve))
      b.shape.B b.shape.J (Nat.sub 131071 lo)))

theorem axis_positive (b : Request) (w : ℕ) {lo hi h : ℕ}
    (hp : 0 < h) (hl : lo ≤ h) (hh : h ≤ hi) (narrow : b.shape.J < 131071-hi)
    (hs : b.slope = 1) (cert : axisCheck b w lo hi = true) :
    let v := b.shape.U / 2
    ((v+1)*(w+1))*b.bank.nodeRows + h*(v+w+2)*b.bank.poleMoment +
      (∑ W ∈ range (b.top h), debitAt b.shape h (b.top h) W b.jet b.slope b.weight
        (axisSlots v w b.seed)) <
      ((v+1)*(w+1))*shapeSum b.shape (fun q j => b.top h+j-q*(131071-h)) := by
  let v := b.shape.U / 2
  let u := (b.seed+1)/2
  refine HelperWindowIntervals.positive b.shape agreement b.reserve lo hi h b.jet b.slope
    b.weight (slotLimit b.shape w u) ((v+1)*(w+1)) (v+w+2) b.bank.nodeRows
    b.bank.poleMoment (axisSlots v w b.seed) hp hl hh narrow ?_ ?_
  · intro k large
    by_cases hj : b.shape.J < k
    · exact Or.inr (Or.inr (by simpa only [hs,Nat.mul_one] using hj))
    have cap : w < k*u := by
      unfold slotLimit at large
      split at large
      · omega
      · rename_i nz
        exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero nz)).mp (by omega)
    exact Or.inl (by unfold axisSlots; rw [show w+1-k*((b.seed+1)/2)=0 from
      Nat.sub_eq_zero_of_le cap, Nat.mul_zero])
  · unfold axisCheck at cert
    dsimp only at cert
    rw [Nat.blt_eq, boundG_eq b.shape _ (axisSlots v w b.seed) (fun _ => rfl),
      limF_eq b.shape] at cert
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, volF_eq] at cert
    simpa only [v,u,HelperWindowIntervals.cutoff,agreement] using cert

end Research6969.PhysicalWindow
