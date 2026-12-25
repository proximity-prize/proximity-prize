import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem scalarCuts60 (t n m v τ tags ℓ δ:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<288202000000)
  (dτ:τ≤ t)
  (sh:1000*t+1289*(2*n+m)≤310550346+1210*v)
  (cut:ℓ=0 ∨ 4*ℓ+t≤311780+2*v)
  (pos:0≤δ) (loss:2*ℓ≤n+δ)
  (bad:4300000000000+1600000000*δ≤341432128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (39965000*t+19423900*n+51036400*m+750000*tags+85571100*ℓ <
    12199628688425+55250000*v+750000*τ) ∧
  (37835331*t+48072000*m+112363200*ℓ <
    11765842185552+3528000*n+48600000*v):=by
  rcases cut with cut|cut <;> constructor <;>linarith
