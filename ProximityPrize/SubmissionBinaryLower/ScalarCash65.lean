import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem unitCash65 (t n m v τ tags ℓ o:ℤ)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<284611000000)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (wide:10*v+o≤7*t-2097166+8*(n+m))
  (half:2*ℓ≤n+2) (quarter:4*ℓ≤n+300) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<288668000000)
  (dτ:τ≤ t)
  (bad:4300000000000≤342080128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  224000≤t∧t≤345000∧
  4357294345+38900*v+4850*o+419875*0+285442*0+54248*0+
    466925*0+63848*0+212100*ℓ+216596*0<19027*t+17054*m+99384*0+15758*n∧
  21*(ℓ+0)+8*(0+0)+2*0+4≤92500∧
  21*(ℓ+0)+8*(0+0)+2*0+4+t+4*n+2*m+2*0+4*0+0+0≤426000∧
  7203900+4*n+2*m+2*0+4*0+0+0≤7149540+t:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
