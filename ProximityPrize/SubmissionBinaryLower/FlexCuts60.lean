import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem scalarCuts60 (t n m v τ tags ℓ:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<286315000000)
  (dτ:τ≤ t)
  (bad:4300000000000≤339488128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (1780000*t+1024679*n+2284679*m+60000*tags+3199500*ℓ <
    541560166708+2430000*v+30000*τ) ∧
  (47659991*t+9958000*n+57958000*m+106920000*ℓ <
    14718870990272+64000000*v):=by
  constructor <;>linarith
