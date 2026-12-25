import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem scalarCuts60 (t n m v τ tags ℓ δ:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<288668000000)
  (dτ:τ≤ t)
  (sh:1000*t+1289*(2*n+m)≤311143000+1210*v)
  (cut:ℓ=0 ∨ 4*ℓ+t≤312060+2*v)
  (pos:0≤δ) (loss:2*ℓ≤n+δ)
  (bad:4300000000000+1600000000*δ≤342080128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (3780500000*t+1094044375*n+4806544375*m+75000000*tags+10326127500*ℓ <
    5525000000*v+75000000*τ+1154930180232500) ∧
  (5623433500*t+6092627893*m+17163086400*ℓ <
    727372107*n+6978000000*v+1750881612660736):=by
  rcases cut with cut|cut <;> constructor <;>linarith
