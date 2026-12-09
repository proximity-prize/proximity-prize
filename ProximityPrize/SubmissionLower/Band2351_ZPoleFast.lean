import ProximityPrize.SubmissionLower.Band2351_ZPack0642

set_option Elab.async false

namespace B2351

set_option Elab.async false
set_option autoImplicit false

/-! Kernel-fast evaluation of the `PoleAffine6970.budget` tail sum (explicit `Nat.*` constants). -/

namespace ZPoleFast
open PoleAffine6970
open Research6969.PhysicalWindow.Fast (mn mn_eq lp nat_div_eq)

def tailTermF (B J e : ℕ) : ℕ :=
  Nat.div
    (Nat.sub
      (Nat.add (Nat.mul (Nat.mul 2 (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))))
          (Nat.sub B (Nat.div (Nat.sub (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))) 1)
            (mn (Nat.add J 1) e))))
        (Nat.mul (Nat.mul (mn (Nat.add J 1) e)
            (Nat.div (Nat.sub (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))) 1) (mn (Nat.add J 1) e)))
          (Nat.add (Nat.div (Nat.sub (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))) 1) (mn (Nat.add J 1) e)) 1)))
      (Nat.mul (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))) (Nat.sub e 1)))
    2

theorem tailTermF_eq (B J e : ℕ) : tailTermF B J e = tailTerm B J e := by
  unfold tailTermF tailTerm
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq]

def tailSumF (B J n : ℕ) : ℕ := lp (fun i => tailTermF B J (Nat.add i 1)) n

theorem tailSumF_eq (B J n : ℕ) : tailSumF B J n = tailSum B J n := by
  unfold tailSumF
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (lp _ n) _ = tailSum B J n + tailTerm B J (n+1)
    rw [ih, ← tailTermF_eq]; rfl

theorem certified_of_fast (B J total : ℕ) (shape : 2*J ≤ B)
    (h : Nat.ble (Nat.add (chargePrefix (B+1) (J+1) (B-J+1)) (tailSumF B J (Nat.mul 2 J))) total = true) :
    P1_7_1.groupedPoleMoment B J ≤ total := by
  apply PoleAffine6970.certified B J total shape
  unfold budget
  have := Nat.ble_eq.mp h
  rwa [tailSumF_eq, Nat.mul_eq] at this

end ZPoleFast

end B2351
