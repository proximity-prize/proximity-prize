import ProximityPrize.SubmissionBinaryLower.FlatLarge81
import ProximityPrize.SubmissionBinaryLower.AS81
import ProximityPrize.SubmissionBinaryLower.FlatRank81
import ProximityPrize.SubmissionBinaryLower.Wdegree81
import ProximityPrize.SubmissionBinaryLower.Combine81
set_option linter.all false

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower
open DE.A73
set_option Elab.async false
set_option linter.all false
theorem assembled81:Balanced81:=by
 apply combine81
 ·intro F _ _ _ _
  exact flatStopConditional81 (F:=F) (@flatLarge81 F _ _ _ _)
 intro F _ _ _ _
 exact @asStop81 F _ _ _
end ProximityPrize.SubmissionBinaryLower
