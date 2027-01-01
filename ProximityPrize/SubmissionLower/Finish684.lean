import ProximityPrize.SubmissionLower.LastMiddle18
import ProximityPrize.SubmissionLower.LowClosure18
import ProximityPrize.SubmissionLower.HighClosure18
import ProximityPrize.SubmissionLower.Completed18
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark
open Koala73.Slices.Orbit.Hemlock7101
theorem nw8L(h₀:ℕ)
  (lower:GoalPacket7101.ExcludeAt 264940000000000000 1 h₀)
  (upper:GoalPacket7101.ExcludeAt 264940000000000000 (h₀+1) 5547):
  ProtocolClaim 7118 182 569:=by
 apply reduction Koala7101.Protocol.scalar_list
 intro r g t B V F a w h ht hm lo hi
 have hb:=pole_bound h (by omega) hm hi
 by_cases cut:B.natDegree≤a+h₀
 · exact GoalPacket7101.exclude_large lower (by decide) h (by omega) hm (by omega) cut
 exact GoalPacket7101.exclude_large upper (by decide) h (by omega) hm (by omega) (by omega)
theorem finish18(h:Aster71.Contact.Window18.LocalBounds):ProtocolClaim 7118 182 569:=by
 refine nw8L 952 nqz3 ?_
 intro r g t B V F a w c hn hm lo hi
 by_cases high:1075≤B.natDegree+a
 · exact Atlas71.Physical.Mixed.Numeric.nC2L c hn hm lo high hi
 exact Aster71.Contact.npy3 (Aster71.Contact.Window18.nB3V h) c hn hm lo (by omega)
