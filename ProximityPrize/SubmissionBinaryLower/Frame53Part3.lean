import Mathlib.Tactic
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2800000 in
theorem companionFrame53_3 {k l s a d o Z i b e:ℤ}
  (s0:0 ≤ i)
  (s1:0≤b)
  (s3:0 ≤ -i+e)
  (s4:0≤1-e)
  (s9:0≤1+2*d-o)
  (s12:0 ≤ -a-2*d+3*o+i)
  (s14:0≤1-Z)
  (s15:0≤a-Z)
  (s24:0 ≤ -l+2*s-o)
  (s30:0 ≤ -d+o-Z+i)
  (s31:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s86:0 ≤ -1-d∨0≤d)
  (s87:0 ≤ -1-o∨0≤o) :
    0≤3*k-2*l+a+2*d-o-2*Z+11*i:=by
 by_contra! hneg
 have hc:3*k-2*l+a+2*d-o-2*Z+11*i ≤ -1:=by clear * - hneg; omega
 rcases s86 with s86 | s86
 ·linarith only [hc,s1,s3,s4,s9,s12,s15,s24,s31,s86]
 ·linarith only [hc,s0,s1,s14,s15,s24,s30,s31,s86]
