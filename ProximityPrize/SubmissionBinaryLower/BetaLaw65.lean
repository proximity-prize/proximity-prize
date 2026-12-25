import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem lawMid65 {l:ℕ} {a H ρ τ y t φ:ℤ} (lw:Law64 l a H ρ τ y t φ)
 (hd:-12≤8*a+20*ρ-8*τ) (hi:8≤τ) (ha:0≤a) (yl:0≤y) (yh:y≤1)
 (tt:0≤t) (pl:-1≤φ) :
 (l=0→2*φ+(a+y+ρ-2*τ)≥-2∧
 (a+y+ρ-2*τ≥0∨2*φ+(a+y+ρ-2*τ)≥t-2∨2*φ+2*(a+y+ρ-2*τ)≥-2)) ∧
 (1≤l∧l≤2→4*φ+(a+y+ρ-2*τ)+t≥-4):=by
 have hb:0≤levelBudget64 a ρ τ y t:=by unfold levelBudget64;omega
 constructor
 · intro h
   have e:=lw.zero h;unfold fee64 at e;omega
 intro h
 rcases (show l=1∨l=2 by omega) with h1|h2
 · by_cases neg:a+y+ρ-2*τ<0
   · have e:=lw.one h1 neg;omega
   omega
 have e:=lw.two h2;unfold fee64 root1 at e;omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
