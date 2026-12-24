import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem scalarCuts60 (t n m v τ tags ℓ c:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:2*ℓ≤2*n-c) (sm:c≤n) (pc:0≤c)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<286898000000)
  (dτ:τ≤ t)
  (bad:4300000000000+1600000000*(n-c)≤340136128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (1771000*t+1072784*n+2272784*m+60000*tags+3152880*ℓ <
    540023828593+2430000*v+30000*τ) ∧
  (42628991*t+4198000*n+52198000*m+106920000*ℓ <
    13203503598272+56080000*v) ∧
  (42949991*t+9958000*n+57958000*m+106920000*ℓ <
    13955338474547+64000000*v):=by
  refine ⟨?_,?_,?_⟩ <;>linarith
