import Mathlib.Tactic
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 2800000 in
theorem companionFrame53_3 {k l s a d o Z i b e:ℤ}
  (m:0 ≤ i)
  (f:0≤b)
  (n:0 ≤ -i+e)
  (p:0≤1-e)
  (q:0≤1+2*d-o)
  (r:0 ≤ -a-2*d+3*o+i)
  (t:0≤1-Z)
  (g:0≤a-Z)
  (h:0 ≤ -l+2*s-o)
  (u:0 ≤ -d+o-Z+i)
  (j:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (c:0 ≤ -1-d∨0≤d)
  (v:0 ≤ -1-o∨0≤o) :
    0≤3*k-2*l+a+2*d-o-2*Z+11*i:=by
 by_contra! hneg
 have hc:3*k-2*l+a+2*d-o-2*Z+11*i ≤ -1:=by clear * - hneg; omega
 rcases c with c|c
 ·linarith only[hc,f,n,p,q,r,g,h,j,c]
 ·linarith only[hc,m,f,t,g,h,u,j,c]
