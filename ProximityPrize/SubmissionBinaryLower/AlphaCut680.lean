import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 920000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
section
theorem O36 (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (AcL:e=1 ->y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<=Ex) (site:e=1 ->i=0 ->0<a ->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -KZ-1+e<=4*R)
  (one:b=1 ->a=1 ->k= -2 ->0<=R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:k%2=0) (KX:R+T-(R+T)%2<=v):
  0<=9*k-4*Z+3*a+2*d-a%2+30*i-2*b+4*v:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.Zd
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have hθ:=p.tX
 have hq:=p.ADu
 have hz:=p.Px
 have hp:=p.Uu
 have ft:=p.mX
 have pl:=p.AEc
 have po:=p.polar
 have bo:=p.AJY
 have pc:=p.AFy
 have pe:=p.ALS
 have hy:0<=y/\y<=1:=by have:=p.source;omega
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a<=4*d+3*y+i:=OC fac hh
 have dd : -i<= d:=by clear * - MO ha hi hy; omega
 have kk:m-2*i<=k:=OB kd
 have az:a%2<=a:=OB ha
 have AQr:a%2<= d+y+i:=by clear * - MO ha hi hy; omega
 have rl: -m-2*i-2*a<=4*R:=OD pl hu hm
 have h4:0<Z ->4*Z<=KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have k2:k%2=0:=OB even
 have bt:a=0 -> b<= k+2*i-m:=by clear * - kk Ov hi bs; omega
 have simple:a%2<=1:=by omega
 have sq:KZ<=2*m+a+3*i\/KZ=4*m+4*i-e:=OD hm hh hp
 have X7:4*R+4*T-4<=4*v:=OB KX
 have ex0:0<=Ex:=ex
 have z4:4*Z<=KZ+1-y:=by
  by_cases pos:0<Z
  .exact h4 pos
  .clear * - hp ha hi hy pos; omega
 by_contra! KG
 rcases sq with At3|AVB
 .have EZy:k+2*i=m/\(m=0\/m=2):=by
   clear * - KG kk z4 ft ro X7 At3 simple az dd hi hy bs ex0 ha k2 hm
   omega
  have zr:4*Z<=2*m+a+3*i+1-y:=OC At3 z4
  have rr:4*R>= -(2*m+a+3*i)-1+e:=OC At3 ro
  have tr:4*T>= -(2*m+a+3*i)-1:=OC At3 ft
  have ne:a=0 ->b=0:=OD bs bt EZy
  clear * - KG EZy zr rr tr rl az simple ne KX hi hy bs ex0 ha MO fac AYf z0 dd
  obtain ⟨eqm,w|w⟩:=EZy<;>subst m<;>rcases (show i=0\/i=1 by clear * - hi; omega) with rfl|rfl<;>grind (liaSteps:=4500) -ring
 .have tz: -m-i<=T:=OD AVB ft hi
  have zz:Z <= m+i:=by clear * - AVB z4 hi hy; omega
  have top:k+2*i=m:=by
   clear * - KG kk zz tz rl X7 az dd hi bs ex0
   omega
  have K3:m%2=0:=OC top k2
  have ne:a=0 ->b=0:=OD bs bt top
  have bound:0<=2*d+(2*i-2*b):=by clear * - dd hi bs ne MO ha hy;omega
  have d1:a+2*d<=4:=by
   clear * - KG top zz tz rl X7 simple hi bs ex0; omega
  have rem:4*R+m+2*i+2*a<=2:=by
   clear * - KG top zz tz rl X7 az bound bs hi ex0 k2; omega
  have K2:Z=m+i/\T= -m-i/\(R+T)%2=1:=by
   clear * - KG top zz tz rl X7 az bound bs hi ex0 k2 KX; omega
  have alt:Z=0\/Z<= -R\/Z<= -g-T:=by
   by_cases pos:0<Z
   .have:=(pc pos).1
    exact OC this hz
   .exact OC z0 pos
  have gg:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2:=by
   clear * - bo hq ho hθ
   by_cases z:0<θ-(m+1)/2-a<;>omega
  have rr:2*R>=(m+1)/2-i-a\/2*R>=2*d+y+2*g-m-i-a:=OD pl hθ ho
  have qlo: -m-i<=R:=OD AVB ro hi
  have hu':m<=4*d+2*y+4*g:=OD hu hθ ho
  have pos:0< Z:=by clear * - KG top ne K2 bs bound X7 qlo KX az z0 hm hi;omega
  have EI0:g=0:=by clear * - alt pos qlo g0 K2;omega
  have narrow:0<= d/\d<=2:=by clear * - hu' EI0 d1 hm hy ha;omega
  clear * - KG top K2 ne bound KX EI0 qlo narrow gg rr hu' K3 hi hy bs MO ha d1 hm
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
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
