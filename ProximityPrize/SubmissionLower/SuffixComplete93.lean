/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixProduce93
import ProximityPrize.SubmissionLower.SuffixRescueDispatch93

/-! Suffix assembly by the Codex GPT-6 math and integration lanes.
    The q280 construction adapts gunjoh001 8991a39f (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
namespace Koala6993.Middle93.Suffix
open Koala6978.Band78A1
open SuffixRescueDispatch93 (surcharge surcharge_total exceptions)
open scoped BigOperators

theorem rescues : Rescues surcharge := by
  intro u del M Γ F D Crt R lo hi safe res k
  exact ⟨_,2566,235,le_rfl,le_rfl,le_rfl,exceptions R k lo hi safe res⟩

private theorem room : SuffixRegular93.overhead + (∑ k, surcharge k) ≤ allowance := by
  rw [surcharge_total]
  decide +kernel

theorem produce2412 : ProducerAt 2412 2669 := producer room rescues

theorem window2412 :
    Koala6993.Closing.Window 2412 2669
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 2412) :=
  window room rescues

#print axioms produce2412
#print axioms window2412
end Koala6993.Middle93.Suffix
