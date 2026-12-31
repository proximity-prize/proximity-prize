import ProximityPrize.SubmissionLower.P16RayMain
import ProximityPrize.SubmissionLower.P16RayTailA
import ProximityPrize.SubmissionLower.P16RayTailB

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Pine71.Biv
def evalMain (x m : ℕ) :=
  let q := Nat.div x 4
  match Nat.mod x 4 with
  | 0 => evalMain0 q m
  | 1 => evalMain1 q m
  | 2 => evalMain2 q m
  | 3 => evalMain3 q m
  | _ => quiet

theorem evalMain_eq (x m : ℕ) : evalMain x m = report 4 mainNet x m := by
  unfold evalMain report
  dsimp only
  rw [show Nat.mod x 4 = x % 4 from rfl]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  generalize x%4 = i at *
  interval_cases i
  · exact evalMain0_eq _ _
  · exact evalMain1_eq _ _
  · exact evalMain2_eq _ _
  · exact evalMain3_eq _ _

def evalTail (x m : ℕ) :=
  let q := Nat.div x 6
  match Nat.mod x 6 with
  | 0 => evalTail0 q m
  | 1 => evalTail1 q m
  | 2 => evalTail2 q m
  | 3 => evalTail3 q m
  | 4 => evalTail4 q m
  | 5 => evalTail5 q m
  | _ => quiet

theorem evalTail_eq (x m : ℕ) : evalTail x m = report 6 tailNet x m := by
  unfold evalTail report
  dsimp only
  rw [show Nat.mod x 6 = x % 6 from rfl]
  have h := Nat.mod_lt x (by decide : 0 < 6)
  generalize x%6 = i at *
  interval_cases i
  · exact evalTail0_eq _ _
  · exact evalTail1_eq _ _
  · exact evalTail2_eq _ _
  · exact evalTail3_eq _ _
  · exact evalTail4_eq _ _
  · exact evalTail5_eq _ _

end Pine71.Biv
end
