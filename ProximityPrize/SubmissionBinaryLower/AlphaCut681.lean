import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem uDIW (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b <= i) (at_node:e=1 -> y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (boost:b=1 -> a=0 -> m+1<=k+2*i)
  (tiny:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<= Ex) (site:e=1 -> i=0 -> 0< a -> 1<=Ex)
  (tp:0<=T+k+3*i) (ro : -π₀-1+e<=4*R)
  (one:b=1 -> a=1 -> k= -2 -> 0<= R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (angle:(k+4*H-2*a-4*R)%8=0) (tilt:(o+2*g-l-2*a-4*R)%8=0)
  (pole:0< Z -> l=2*Z-o) :
  0<=9*k-12*Z+2*a+4*d+28*i:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have hθ:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have hy:0<= y/\y<=1:=by have:=p.source; omega
 have hi:0<= i/\i<= e/\e<=1:=by have:=p.site; omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a<=4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i<= d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i<= k:=by clear * - kd; omega
 have az:a%2<= a:=by clear * - ha; omega
 have cheap:a%2<= d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a<=4*R:=by clear * - pl hu hm; omega
 have h4:0< Z -> 4*Z<=π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 clear * - hi hy ha hh hm kd hl hz ho hf hθ hq po bo ft pc hp angle pole fac fee dd kk az h4
 grind (liaSteps:=48000) (splits:=65) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem uBFF (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b <= i) (at_node:e=1 -> y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (boost:b=1 -> a=0 -> m+1<=k+2*i)
  (tiny:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<= Ex) (site:e=1 -> i=0 -> 0< a -> 1<=Ex)
  (tp:0<=T+k+3*i) (ro : -π₀-1+e<=4*R)
  (one:b=1 -> a=1 -> k= -2 -> 0<= R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (angle:(k+4*H-2*a-4*R)%8=0) (tilt:(o+2*g-l-2*a-4*R)%8=0)
  (pole:0< Z -> l=2*Z-o) :
  0<=9*k-12*Z+2*a+4*d+30*i-2*(a%2)+2*H:=by
 have first:=uDIW p g0 gg yy bs at_node rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go angle tilt pole
 by_contra! bad
 have special:a%2=1/\i=0/\H=0/\9*k-12*Z+2*a+4*d+28*i=0:=by
  have:=p.site
  clear * - first bad this hn even;omega
 obtain ⟨odd,i0,h0,fe⟩:=special
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have hθ:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have hy:0<= y/\y<=1:=by have:=p.source; omega
 have hi:0<= i/\i<= e/\e<=1:=by have:=p.site; omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a<=4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i<= d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i<= k:=by clear * - kd; omega
 have az:a%2<= a:=by clear * - ha; omega
 have cheap:a%2<= d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a<=4*R:=by clear * - pl hu hm; omega
 have h4:0< Z -> 4*Z<=π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 subst i H
 have zpos:0< Z:=by clear * - fe odd ha hm kk dd; omega
 have k2:k%4=2:=by clear * - even odd;omega
 have loss:=pole zpos
 have p4:=h4 zpos
 have tall:π₀<=2*m+a\/π₀=4*m-e:=by clear * - hm hh hp; omega
 obtain ⟨h1,h2⟩:=pc zpos
 rcases tall with light|heavy
 .have slim:k<=1:=by
   clear * - light fee fe kk hm odd p4 hy ha
   omega
  clear * - slim kk hm k2;omega
 .have bound:2*a+4*d<=3*k:=by clear * - p4 heavy fe kk hi hy;omega
  have mz:Z<= m:=by clear * - heavy p4 hy hi;omega
  have apos:1<= a:=by clear * - odd ha;omega
  have near:Z+g<= m:=by
   have lpos:0< l:=by clear * - loss fe ho mz kk hy apos k2 hm; omega
   clear * - lpos hl hθ loss;omega
  have nz:¬ (m=k/\a=1/\e=0):=by
   rintro ⟨eqm,ea,ez⟩
   have ge:2<= k:=by clear * - hm kk k2;omega
   have par:=pe (by clear * - ge eqm;omega) (by clear * - ge eqm ea ez;omega)
   clear * - par eqm ea ez k2;omega
  have hhg:2*θ<3*m:=by
   by_contra! hge
   have edge:m=k/\a=1/\y=1/\g=0:=by
    clear * - hge near fe kk mz hy apos ho hθ g0
    omega
   have eo:e=1:=by clear * - edge nz hi;omega
   have y0:=at_node eo
   clear * - edge y0;omega
  have pol:=po (by clear * - hhg; omega)
  have either:m+y-a<=4*g\/3*m-4*d+2*e-2<=12*g:=by
   clear * - pol sharp hθ ho hq
   by_cases pos:0<θ-(m+1)/2-a-e<;>omega
  rcases either with case1|case2
  .have eq:k=m/\4*g=m+y-a:=by
    clear * - case1 near kk fe fee;omega
   clear * - eq pol k2 hθ ho angle fee fe near kk case1
   omega
  .clear * - case2 near fe kk apos nz hi
   omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
