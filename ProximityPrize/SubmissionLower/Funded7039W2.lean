import ProximityPrize.SubmissionLower.Cell7039W2
import ProximityPrize.SubmissionLower.Funding7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
theorem funding2 : Funding cell2 where
  separated := by decide +kernel
  lowTwo := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell2.hi) h)
  lowThree := fun _ h => False.elim ((by decide +kernel : ¬2031 ≤ cell2.hi) h)
  midSmall := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell2.hi) h)
  midLarge := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell2.hi) h)
  midThree := fun _ h => False.elim ((by decide +kernel : ¬2601 ≤ cell2.hi) h)
  endSmall := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell2.hi) h)
  endFive := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell2.hi) h)
  endSeven := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell2.hi) h)
  endEight := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell2.hi) h)
  lateEight := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell2.hi) h)
  endShort := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell2.hi) h)
  endSix := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell2.hi) h)
  endNine := fun _ h => False.elim ((by decide +kernel : ¬2901 ≤ cell2.hi) h)
  lateNine := fun _ h => False.elim ((by decide +kernel : ¬3001 ≤ cell2.hi) h)
  endLong := fun _ h => False.elim ((by decide +kernel : ¬3201 ≤ cell2.hi) h)
  midSeven := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell2.hi) h)
  midNine := fun _ h => False.elim ((by decide +kernel : ¬2751 ≤ cell2.hi) h)
  midLong := fun _ h => False.elim ((by decide +kernel : ¬3101 ≤ cell2.hi) h)

end Koala7039
