import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 920000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
theorem row46P (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b <= i) (at_node:e=1 -> y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (boost:b=1 -> a=0 -> m+1<=k+2*i)
  (tiny:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<= Ex) (site:e=1 -> i=0 -> 0< a -> 1<=Ex)
  (tp:0<=T+k+3*i) (ro : -π₀-1+e<=4*R)
  (one:b=1 -> a=1 -> k= -2 -> 0<= R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:k%2=0) (pay:R+T-(R+T)%2<= v) :
  0<=9*k-4*Z+3*a+2*d-a%2+30*i-2*b+4*v:=by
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
 have k2:k%2=0:=by clear * - even; omega
 have bt:a=0 -> b<= k+2*i-m:=by clear * - kk boost hi bs; omega
 have simple:a%2<=1:=by omega
 have sq:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=by clear * - hm hh hp; omega
 have price:4*R+4*T-4<=4*v:=by clear * - pay; omega
 have ex0:0<= Ex:=ex
 have z4:4*Z<=π₀+1-y:=by
  by_cases pos:0< Z
  .exact h4 pos
  .clear * - hp ha hi hy pos; omega
 by_contra! bad
 rcases sq with light|heavy
 .have mcase:k+2*i=m/\(m=0\/m=2):=by
   clear * - bad kk z4 ft ro price light simple az dd hi hy bs ex0 ha k2 hm
   omega
  have zr:4*Z<=2*m+a+3*i+1-y:=by clear * - light z4;omega
  have rr:4*R >= -(2*m+a+3*i)-1+e:=by clear * - light ro;omega
  have tr:4*T >= -(2*m+a+3*i)-1:=by clear * - light ft;omega
  have ne:a=0 -> b=0:=by clear * - bs bt mcase;omega
  clear * - bad mcase zr rr tr rl az simple ne pay hi hy bs ex0 ha fee fac tiny z0 dd
  obtain ⟨eqm,w|w⟩:=mcase<;>subst m<;>rcases (show i=0\/i=1 by clear * - hi; omega) with rfl|rfl<;>grind (liaSteps:=4500) -ring
 .have tz : -m-i<=T:=by clear * - heavy ft hi; omega
  have zz:Z <= m+i:=by clear * - heavy z4 hi hy; omega
  have top:k+2*i=m:=by
   clear * - bad kk zz tz rl price az dd hi bs ex0
   omega
  have kk2:m%2=0:=by clear * - top k2; omega
  have ne:a=0 -> b=0:=by clear * - bs bt top; omega
  have bound:0<=2*d+(2*i-2*b):=by clear * - dd hi bs ne fee ha hy;omega
  have d1:a+2*d<=4:=by
   clear * - bad top zz tz rl price simple hi bs ex0; omega
  have rem:4*R+m+2*i+2*a<=2:=by
   clear * - bad top zz tz rl price az bound bs hi ex0 k2; omega
  have boost4:Z=m+i/\T= -m-i/\(R+T)%2=1:=by
   clear * - bad top zz tz rl price az bound bs hi ex0 k2 pay; omega
  have alt:Z=0\/Z<= -R\/Z<= -g-T:=by
   by_cases pos:0< Z
   .have:=(pc pos).1
    clear * - this hz; omega
   .clear * - z0 pos;omega
  have gg:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2:=by
   clear * - bo hq ho hθ
   by_cases z:0<θ-(m+1)/2-a<;>omega
  have rr:2*R>=(m+1)/2-i-a\/2*R>=2*d+y+2*g-m-i-a:=by clear * - pl hθ ho; omega
  have qlo : -m-i<=R:=by clear * - heavy ro hi;omega
  have hu':m<=4*d+2*y+4*g:=by clear * - hu hθ ho;omega
  have pos:0< Z:=by clear * - bad top ne boost4 bs bound price qlo pay az z0 hm hi;omega
  have gzero:g=0:=by clear * - alt pos qlo g0 boost4;omega
  have narrow:0<= d/\d<=2:=by clear * - hu' gzero d1 hm hy ha;omega
  clear * - bad top boost4 ne bound pay gzero qlo narrow gg rr hu' kk2 hi hy bs fee ha d1 hm
  subst g
  obtain ⟨dl,dh⟩:=narrow
  interval_cases d<;>grind (liaSteps:=6500) -ring
end
section
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
