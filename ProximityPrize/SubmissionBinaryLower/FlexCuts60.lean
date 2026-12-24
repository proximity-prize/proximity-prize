import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem scalarCuts60 (t n m v τ tags ℓ:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<286894000000)
  (dτ:τ≤ t)
  (sh:1000*t+1289*(2*n+m)≤309383000+1209*v)
  (cut:ℓ=0 ∨ 4*ℓ+t≤311780+2*v)
  (bad:(4300000000000+(if n≤2000 then 0 else 300000000000))≤340136128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (43915000*t+25084256*n+56584256*m+1462500*tags+82129320*ℓ <
    13393893179737+60750000*v+750000*τ) ∧
  (44835331*t+4472000*n+52472000*m+112363200*ℓ <
    13880986297552+59600000*v):=by
  rcases cut with cut|cut <;> split at bad <;> constructor <;>linarith
