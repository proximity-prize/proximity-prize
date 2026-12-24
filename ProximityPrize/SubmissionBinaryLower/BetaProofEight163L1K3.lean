import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight163L1K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 864759*(a%2)≤482515*(8*a+20*ρ-8*τ)+172356*H-32476*a+449832*y-139874*τ+174844*max 0 (τ-8)+86176*φ-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
