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
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<289252000000)
  (dτ:τ≤ t)
  (sh:1000*t+1289*(2*n+m)≤311701000+1210*v)
  (cut:ℓ=0 ∨ 4*ℓ+t≤312821+2*v)
  (pos:0≤δ) (loss:2*ℓ≤n+δ)
  (bad:((if n+m+v≤7707 ∧ n-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤342728128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (1364800*t+449375*n+1728875*m+30000*tags+3612330*ℓ <
    1972200*v+30000*τ+417477435625) ∧
  (5190186000*t+5723524277*m+16858420824*ℓ <
    1096475723*n+6574000000*v+1618993285736464):=by
  split_ifs at bad with h
  ·rcases cut with cut|cut <;> constructor <;> linarith
  have cases:7708≤n+m+v ∨ δ+133≤n:=by omega
  rcases cases with large|many <;> rcases cut with cut|cut <;> constructor <;> linarith
