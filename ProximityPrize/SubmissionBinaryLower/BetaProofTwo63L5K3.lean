import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixTwo63L5K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:2∣τ) (jl:l=5):
 864759*(a%2)≤327008*(8*a+20*ρ-8*τ)+1458596*H-74660*a+1240*y-1383929*τ+1995029*max 0 (τ-2)-3588514+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
