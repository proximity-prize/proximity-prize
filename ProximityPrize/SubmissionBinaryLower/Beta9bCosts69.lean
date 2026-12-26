import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63

set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem shared9blong_fee68 {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (j:1≤l∧l≤2)
 (dy:8*a+20*ρ-8*τ≥0) (h:0≤H) (lo:0≤y) (hi:y≤1)
 (pl:-1≤φ) (big:8≤τ) :
 2*τ-a-y-ρ-t-4≤4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have nt:0≤t:=by omega
 have law:=s.law64 (by omega) big
 have bp:0≤levelBudget64 a ρ τ y t:=by
  unfold levelBudget64
  clear * - ha dy tt big h lo hi
  omega
 by_cases neg:a+y+ρ-2*τ<0
 ·rcases (show l=1∨l=2 by omega) with ll|ll
  ·have fee:=law.one ll neg
   clear * - fee nt bp pl
   omega
  ·have fee:=law.two ll
   unfold fee64 root1 at fee
   clear * - fee nt bp pl
   omega
 clear * - pl neg nt
 omega

theorem shared9bfirstFee69 {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (lev:l=1)
 (lo:-12≤8*a+20*ρ-8*τ) (mh:-1≤H) (yl:0≤y) (yh:y≤1) (pl:-1≤φ)
 (high:8≤τ) : 2*τ-a-y-ρ-t-1≤φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have bp:0≤levelBudget64 a ρ τ y t:=by
  unfold levelBudget64
  clear * - ha lo high tt mh yl yh
  omega
 by_cases hn:a+y+ρ-2*τ<0
 ·have fee:=(s.law64 (by omega) high).one lev hn
  clear * - fee bp tt mh ha yl
  omega
 clear * - pl tt mh ha yl hn
 omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
