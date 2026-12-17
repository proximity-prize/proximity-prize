/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixGradeSevenSource93

/- Checked source shapes from the private 69.91 rescue, retuned by Codex GPT-6
   from gunjoh001 8991a39f (Apache-2.0). Each band keeps its order-two supply
   at its lower seed degree and prices its maximum seed degree. -/
set_option autoImplicit false
namespace Koala6978.Band78A1.SuffixRescueBands93
open SuffixGradeSevenSource93 (Entry atHeight)
open Koala6993.Tail93 (src41 src44 src49 src53 ok41 ok44 ok49 ok53 Sound)
abbrev Slot := Fin 12
def entries : Slot → Entry := ![
  ⟨src53,2,1,34,1512⟩,
  ⟨src49,2,35,72,371⟩,
  ⟨src53,3,1,24,925⟩,
  ⟨src49,3,25,56,484⟩,
  ⟨src44,3,57,70,340⟩,
  ⟨src49,4,1,39,869⟩,
  ⟨src44,4,40,68,442⟩,
  ⟨src44,5,1,59,1030⟩,
  ⟨src41,5,60,64,548⟩,
  ⟨src44,6,1,52,739⟩,
  ⟨src41,6,53,60,565⟩,
  ⟨src49,7,1,17,462⟩]
def choose (a s : ℕ) : Slot :=
  if a = 2 then (if s ≤ 34 then 0 else 1) else
  if a = 3 then (if s ≤ 24 then 2 else if s ≤ 56 then 3 else 4) else
  if a = 4 then (if s ≤ 39 then 5 else 6) else
  if a = 5 then (if s ≤ 59 then 7 else 8) else
  if a = 6 then (if s ≤ 52 then 9 else 10) else
  if a = 7 then ( 11) else
  0
theorem source (i : Slot) : Sound (entries i).source := by
  fin_cases i <;> first | exact ok41 | exact ok44 | exact ok49 | exact ok53
set_option maxHeartbeats 15000000 in
theorem guards (i : Slot) :
    atHeight 2412 (entries i) = true ∧ atHeight 2669 (entries i) = true ∧
      (entries i).source.b * (131071-2412) < (entries i).source.m * 179506 := by
  fin_cases i <;> decide +kernel
#print axioms guards
end Koala6978.Band78A1.SuffixRescueBands93
