/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixComplete93

/-!
Top-level 69.93 middle window deliverable (`2412..2669`) for `Koala6993.Closing`.
Combines Half A (`MiddleWindow93`, cash cap 152.7Q) and Half B (`SuffixComplete93`,
with 134.17T slack below the 152.7Q cash cap) to prove the exact 69.93 middle
window bound at `A = 179506`, `H = 34203`, `windowBudget markCap 2412 = 274740684965377448`.
-/
set_option autoImplicit false

namespace Koala6993.MiddleWindow

theorem middle :
    Koala6993.Closing.Window 2412 2669
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412) :=
  Koala6993.Middle93.Suffix.window2412

#print axioms middle

end Koala6993.MiddleWindow
