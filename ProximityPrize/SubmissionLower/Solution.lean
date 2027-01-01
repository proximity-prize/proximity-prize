import ProximityPrize.SubmissionLower.HighClosure19
import ProximityPrize.SubmissionLower.LowClosure19
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.CapFinish19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.Benchmark
open Koala7101
theorem candidate:ProtocolClaim 7119 246 769:=by
 refine Koala7101.join19 Koala7101.Protocol.scalar_list low_complete19 ?_ ?_
 · intro r g t B V F a w ch hc hm lo _ hi
   exact Aster71.Orchard.lastMiddle19 Aster71.Orchard.Cap19.full ch hc hm lo (by simpa using hi)
 · intro r g t B V F a w c n h lo hi ht
   exact Atlas71.Physical.Mixed.Numeric.upper_large19 c n h lo (by simp only[if_true] at ht;omega) hi
end ProximityPrize.Benchmark
