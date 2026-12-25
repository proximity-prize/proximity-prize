import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith

set_option linter.all false

section UnitScalarCash65
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem unitCash65 (t n m v τ tags ℓ o:ℤ)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<285700000000)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (wide:10*v+o≤7*t-2097166+8*(n+m))
  (half:2*ℓ≤n+2) (quarter:4*ℓ≤n+300) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<289811000000)
  (dτ:τ≤ t)
  (bad:4300000000000≤343376128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  214000≤t∧t≤348500∧
  4408294345+38900*v+4850*o+419875*0+285442*0+54248*0+
    430975*0+63848*0+212100*ℓ+216596*0<19027*t+17054*m+99384*0+15758*n∧
  21*(ℓ+0)+8*(0+0)+2*0+4≤98500∧
  21*(ℓ+0)+8*(0+0)+2*0+4+t+4*n+2*m+2*0+4*0+0+0≤434000∧
  7203900+4*n+2*m+2*0+4*0+0+0≤7149220+t:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitScalarCash65

section UnitBlendCuts60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem scalarBlend60 (t n m v τ tags ℓ o:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (wide:10*v+o≤7*t-2097166+8*(n+m))
  (pl:0≤ℓ) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<289811000000)
  (dτ:τ≤ t)
  (δ:ℤ) (pos:0≤δ) (gl:2*ℓ≤n+δ)
  (bad:4300000000000+1600000000*δ≤343376128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  ℓ+0≤1477460∧0≤(2*(4*1048575+t-4*0-0-5*0)+4*1477460-4*ℓ-4*0+t-(313581+2*v))∧(2*(4*1048575+t-4*0-0-5*0)+4*1477460-4*ℓ-4*0+t-(313581+2*v))+8*(0+0-0)≤15100000∧
  104*(1048575+0)+24*t+80*(0+0-0)+500≤8*(2*(4*1048575+t-4*0-0-5*0)+4*1477460-4*ℓ-4*0+t-(313581+2*v))∧
  (4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+200+324*(1048575+0)+360*(0+0-0)<36*(2*(4*1048575+t-4*0-0-5*0)+4*1477460-4*ℓ-4*0+t-(313581+2*v))+23999900∧
  10000*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+3900000+3002801*(1048575+0)+2164802*(0+0-0)+240000*t<360200*(2*(4*1048575+t-4*0-0-5*0)+4*1477460-4*ℓ-4*0+t-(313581+2*v))∧
  100*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+39000+36321*(1048575+0)+32562*(0+0-0)+2400*t<4020*(2*(4*1048575+t-4*0-0-5*0)+4*1477460-4*ℓ-4*0+t-(313581+2*v))+439*(2*(1048575+0)-3*t-6):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitBlendCuts60

section UnitFlexCuts60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem scalarCuts60 (t n m v τ tags ℓ δ:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<289811000000)
  (dτ:τ≤ t)
  (sh:1000*t+1286*(2*n+m)≤312258000+1210*v)
  (cut:ℓ=0 ∨ 4*ℓ+t≤313581+2*v)
  (pos:0≤δ) (loss:2*ℓ≤n+δ)
  (bad:((if n+m+v≤7707 ∧ n-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤343376128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (164225*t+61450*n+208900*m+3750*tags+412560*ℓ <
    228375*v+3750*τ+50222471900) ∧
  (9878017*t+10986960*m+34312320*ℓ <
    3013040*n+12400000*v+3086211760384):=by
  split_ifs at bad with h
  ·rcases cut with cut|cut <;> constructor <;> linarith
  have cases:7708≤n+m+v ∨ δ+133≤n:=by omega
  rcases cases with large|many <;> rcases cut with cut|cut <;> constructor <;> linarith
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexCuts60
