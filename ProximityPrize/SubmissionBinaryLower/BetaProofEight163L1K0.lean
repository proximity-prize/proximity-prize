import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight163L1K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 864759*(a%2)≤482515*(8*a+20*ρ-8*τ)+172356*H-32476*a+449832*y-139874*τ+174844*max 0 (τ-8)+86176*φ+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases lo:8*a+20*ρ-8*τ= -12
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   have aa:a=1:=by clear * - ha pol lo;omega
   have rr:ρ= -1:=by clear * - aa lo;omega
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:8≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-8 by omega)]
  have paypar:a%2=0:=by clear * - az lo;omega
  rw[paypar]
  have cap:a≤H+ 1:=by clear * - pol mh gt lo;omega
  clear * - cap big weak mh hn mn;omega
 have high: -8≤8*a+20*ρ-8*τ:=by clear * - d lo;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
