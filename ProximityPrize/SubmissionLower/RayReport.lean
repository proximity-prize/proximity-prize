import ProximityPrize.SubmissionLower.RayMain
import ProximityPrize.SubmissionLower.RayTailA
import ProximityPrize.SubmissionLower.RayTailB
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
set_option Elab.async false
noncomputable section
namespace Aster71.Biv
def evalMain (x m : ℕ) :=
  match x%4 with
  | 0 => evalMain0 (x/4) m
  | 1 => evalMain1 (x/4) m
  | 2 => evalMain2 (x/4) m
  | 3 => evalMain3 (x/4) m
  | _ => quiet

theorem evalMain_eq (x m : ℕ) : evalMain x m = report 4 mainNet x m := by
  unfold evalMain report
  have h := Nat.mod_lt x (by decide : 0 < 4)
  generalize x%4 = i at *
  interval_cases i
  · exact evalMain0_eq _ _
  · exact evalMain1_eq _ _
  · exact evalMain2_eq _ _
  · exact evalMain3_eq _ _

def evalTail (x m : ℕ) :=
  match x%6 with
  | 0 => evalTail0 (x/6) m
  | 1 => evalTail1 (x/6) m
  | 2 => evalTail2 (x/6) m
  | 3 => evalTail3 (x/6) m
  | 4 => evalTail4 (x/6) m
  | 5 => evalTail5 (x/6) m
  | _ => quiet

theorem evalTail_eq (x m : ℕ) : evalTail x m = report 6 tailNet x m := by
  unfold evalTail report
  have h := Nat.mod_lt x (by decide : 0 < 6)
  generalize x%6 = i at *
  interval_cases i
  · exact evalTail0_eq _ _
  · exact evalTail1_eq _ _
  · exact evalTail2_eq _ _
  · exact evalTail3_eq _ _
  · exact evalTail4_eq _ _
  · exact evalTail5_eq _ _

end Aster71.Biv
end
