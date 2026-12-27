import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option maxHeartbeats 1800000
structure AlphaCompanionOrderRows (o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e:ℤ):Prop where
 site:(e=0∧i=0)∨(e=1∧i=0)∨(e=1∧i=1)
 parity37:0 < m→a+e-i < m→(a+e-i-m)%2=0
 leading:0≤a
 middle: -i≤h
 factor:a+h=2*o+y
 wronskian:θ=o+2*g
 plane:0≤m
 plane_upper:m≤2*θ
 determinant:2*((m+1)/2)-2*i≤k
 companion:loss≤max 0 (2*m-θ)+2*i
 source:y=0∨y=1
 second_source:z=0∨z=1
 denominator:0≤zd
 second_factor:o=2*d₂+z
 second_wronskian:Q=d₂+2*g₁
 polar:θ-m<(m+1)/2→θ-m-i-a=2*R
 polar_lower:min ((m+1)/2) (θ-m)-i≤a+2*R
 leading_odd:o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2≤Q
 quartic:piBound=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
 fourth: -(piBound+1)≤4*T
 second_companion:0<Z →
  Z≤max (-(zd+R)) (-(g₁+T))∧4*Z≤max (piBound-4*zd) (-z-4*T)
