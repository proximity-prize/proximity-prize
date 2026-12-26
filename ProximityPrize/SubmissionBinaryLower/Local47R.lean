import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases

section Batch68BlockLocal50P
set_option linter.all false

section
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row50T (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (go:(g-zd)%4=0)
  (prior:0≤3*k-l-2*Z+a+4*d-2*o+9*i+zd) :
  0≤3*k-l-2*Z+a+6*d-3*o+(a%2)+10*i-2*b+2*zd:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 by_contra! bad
 have special:i=1∧e=1∧b=1∧y=1∧zd=0∧a%2=0∧3*k+a+7=l+2*Z:=by
  clear * - even bad prior ho hi hy hz par bs
  omega
 obtain ⟨i1,e1,b1,y1,zd0,ae,goal⟩:=special
 have high:4≤ g:=by
  have:=at_node e1
  clear * - go y1 zd0 this
  split at this<;>omega
 have kstrong:m-1≤ k:=by
  by_cases mm:0< m
  ·have:=boost b1 (.inr mm)
   clear * - this i1;omega
  clear * - mm kk i1 hm even ae;omega
 have opos : -1≤ o:=by clear * - ho dd i1 y1;omega
 have gap:3*k+a+7+o≤4*Z:=by clear * - goal rel;omega
 have kn:0≤ k:=by clear * - even kstrong hm;omega
 have heavy:π₀=4*m+3:=by
  clear * - gap kstrong tight hp e1 i1 y1 hh hm opos kn
  omega
 have tlo : -m-1≤ T:=by clear * - heavy ft;omega
 have pos:0< Z:=by clear * - gap kstrong hm ha opos;omega
 have alt:=(pc pos).1
 have gm:a+o+4*g≤ m:=by
  clear * - alt zd0 rl i1 tlo gap kstrong hm ha opos high tight heavy y1
  omega
 have low:θ-m<(m+1)/2:=by clear * - hθ gm ha hm high;omega
 have eq:=po low
 clear * - low eq sharp hθ hq ho gm hm ha e1 i1 y1 opos high
 by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row50E (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (eq:2*U=R-T) (pay:T+U-U%2≤ v)
  (je:(o-l+2*zd-2*a)%4=0) (go:(g-zd)%2=0) :
  0≤9*k-l-2*Z+3*a+3*d-2*o-(a%2)+33*i-5*b+zd+8*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp;omega
 have vv : -π₀-1≤4*v:=by
  clear * - ft ro eq hi pay
  by_cases su:U<0<;>omega
 by_contra! neg
 have bad:9*k-4*Z+3*a+d-y-(a%2)+33*i-5*b+zd+8*v<0:=by
  clear * - neg rel ho;omega
 have k2:k%2=0:=by clear * - even;omega
 have od:a%2≤1:=by omega
 have eb:e=0∨e=1:=by clear * - hi;omega
 have ib:i=0∨i=1:=by clear * - hi;omega
 have yb:y=0∨y=1:=by clear * - hy;omega
 by_cases light:π₀≤2*m+a+3*i
 ·have key:m=0∧k= -2*i:=by
   clear * - tight bad light vv kk k2 od bs dd hi hz hm;omega
  have low:4*v≥ -a-3*i∧4*Z≤ a+3*i∧a%2=i:=by
   clear * - light key even vv tight hy hi;omega
  have dn:0≤ d:=by clear * - low fee hy hi ha; omega
  have same:d=0∧zd=0∧y=1∧a+3*i=4*Z∧l=2*Z-o:=by
   clear * - neg low ho key hz bs hy dn rel
   omega
  clear * - neg low fee rel ho key dn hi hz bs ib same ha je
  rcases ib with rfl|rfl<;>omega
 have heavy:=sq.resolve_left light
 have pm:0< m:=by clear * - heavy light ha hi;omega
 have tt : -m-i≤T:=by clear * - heavy ft hi;omega
 have zz:Z≤ m+i:=by clear * - heavy tight hi hy;omega
 have price:4*R+4*T-8≤8*v:=by clear * - eq pay;omega
 have top:k+2*i=m:=by
  clear * - bad kk price zz tt rl az dd hi hy bs hz tight heavy
  by_cases dn:d<0<;>omega
 have eb0:b=0:=by
  clear * - boost bs top hm hi hp heavy ha;omega
 have rem:4*(m+i-Z)+(4*R+m+2*i+2*a)+4*(T+m+i)+a-a%2+d-y+5*i+zd<8:=by
  clear * - top price bad eb0;omega
 have rr4:(4*R+m+2*i+2*a)%4=0:=by clear * - top even;omega
 have two:m≥2:=by clear * - top pm even;omega
 have edge:a=1 → i=0 → y=1 → 0< g:=by
  intro h h0 y1
  have e1:e=1:=by
   by_contra mn
   have:=pe pm (by clear * - two h h0 mn hi;omega)
   clear * - this even top h h0 mn hi;omega
  have:=at_node e1
  clear * - this y1;split at this<;>omega
 have vb : -m-i≤v:=by clear * - heavy vv hi;omega
 have alt:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases pos:0< Z
  ·have:=(pc pos).1
   clear * - this hz; omega
  ·clear * - pos z0;omega
 have nd:0≤ d-y+5*i+zd+a-a%2:=by
  by_contra! low
  have c0:i=0∧y=1∧a≤1∧d=0∧zd=0:=by
   clear * - low az dd hi hy hz od;omega
  have gr0:g≥2:=by
   by_contra! gn
   have gZ:g=0:=by clear * - c0 go g0 gn;omega
   have one1:a=1:=by clear * - c0 two hu hθ ho gZ top even ha;omega
   exact gn.not_ge (by have:=edge one1 c0.1 c0.2.1; clear * - this gZ;omega)
  rcases alt with z|zr|zt
  ·have lm:m=2∧T= -m∧4*R+m+2*a=0:=by
    clear * - z c0 rem rl tt az two;omega
   clear * - lm eq ha c0;omega
  ·have uu:m=2∧a=1:=by
    clear * - c0 zr rl rem az two ha tt top even;omega
   have ne:R≥0:=by clear * - uu c0 pl gr0 hθ ho;omega
   clear * - c0 rem rl zr ne uu tt;omega
  ·have eq0:g=2∧4*R+m+2*a=0∧T= -m:=by
    clear * - c0 zt rl rem gr0 az tt;omega
   have lo:θ=5:=by clear * - hθ ho c0 eq0;omega
   by_cases over:θ-m<(m+1)/2
   ·have:=po over
    clear * - this c0 eq0 lo eq ha;omega
   clear * - over two c0 eq0 lo top even ha eq;omega
 have mid:m+2*i+2*a<4*Z:=by clear * - nd top bad eb0 vb;omega
 have gr:Z+g+T≤0:=by
  have:=(pc (by clear * - ha hm hi mid;omega)).1
  clear * - this mid rl hz; omega
 let w:=4*R+m+2*i+2*a
 have wn:0≤ w:=by unfold w;clear * - rl;omega
 have fb:w+4*(m+i-Z)+4*(T+m+i)+5*i+a-a%2+d-y+zd<8*(U%2):=by
  unfold w
  clear * - bad top eq pay eb0
  omega
 have clean:T= -m-i∧U%2=1∧w≤7∧Z≥ m+i-1∧g≤1:=by
  clear * - fb wn nd gr tt zz g0
  clear_value w
  omega
 obtain ⟨td,eq1,w7,zt,g1⟩:=clean
 have ww:w=0∨w=4:=by clear * - wn w7 rr4;unfold w at *;omega
 have sh:(w+3*m+2*i-2*a)%16=8:=by unfold w; clear * - eq1 eq td;omega
 have pr:(2*m≤ w∧3*m≤4*d+2*y+4*g)∨4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have eq:=po q
   right; clear * - eq hθ ho;omega
  ·left;clear * - q pl ho hθ;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i≤0∨2*y-8*g-w+2*m+2*e-2≤0:=by
  unfold w
  clear * - sharp hq hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left;omega
 have endcost:w+4*(m+i-Z)+5*i+a-a%2+d-y+zd+(2*Z-o-l)<8:=by
  unfold w;clear * - neg eq pay td top eb0 ho;omega
 have mg:g+Z≤ m+i:=by clear * - gr td;omega
 have front:i=1 → y=1 → g>0:=by
  intro u v
  have:=at_node (by clear * - u hi;omega)
  clear * - this v;split at this<;>omega
 clear * - front endcost edge mg zz ww sh pr sx two je go rel ha hz dd od az hi hy fee g0 ho g1
 clear_value w
 rcases ww with rfl|rfl
 ·have eqm:4*d+2*y+4*g=m:=by clear * - pr two;omega
  have gg:g=0∨g=1:=by clear * - g0 g1;omega
  rcases gg with rfl|rfl
  ·have eqf:a=4*d+3*y+i:=by clear * - eqm sx hy two hi fee;omega
   have hd:d≥2:=by clear * - eqf eqm sh hy hi dd;omega
   clear * - hd eqf endcost zz hi hy hz rel od;omega
  ·have sm:i=0∧d≤4∧a≤3:=by
    clear * - endcost go rel mg od az dd hz hi hy;omega
   have alt:a=4*d+3*y∨(y=0∧d=0):=by
    clear * - eqm sm sx fee hi dd hy;omega
   clear * - eqm sm alt sh hy hi dd fee ha;omega
 ·have sm:i=0∧a≤5∧g=0:=by
   clear * - endcost go rel mg zz od az dd hz hi hy g0 front;by_cases gg:g=0<;>omega
  have em:m=2:=by
   clear * - endcost rel zz sm pr sx two hz dd hi hy od
   omega
  have ea:a=1:=by clear * - sh sm em ha;omega
  have ey:y=0:=by clear * - edge sm hy ea;omega
  have d2:2≤ d:=by clear * - em sm pr ey;omega
  clear * - em sm ey ea d2 je go hz ho rel zz endcost;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row50P (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:k%2=0) (pay:R+T-(R+T)%2≤ v) :
  0≤6*k+3*a-(a%2)+20*i-2*b+4*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp;omega
 rcases sq with light|heavy
 ·have vv : -2*π₀-2≤4*v:=by clear * - ft ro hi pay;omega
  clear * - light vv hm kk ha az hi bs ft ro pay boost
  by_cases mm:1≤ m
  ·omega
  by_cases aa:2≤ a
  ·omega
  interval_cases a<;>rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have tt : -m-i≤T:=by clear * - heavy ft hi;omega
 have vv : -5*m-6*i-2*a-4≤4*v:=by clear * - tt rl pay;omega
 by_contra! neg
 have cut:m≤3:=by clear * - vv neg kk bs ha az;omega
 have par2:m=0∨m=2:=by clear * - vv neg kd bs ha az cut hm; omega
 rcases par2 with mm|mm
 ·have aa:a=0:=by clear * - hp heavy mm hi ha; omega
  clear * - tt pay aa mm rl hi kk bs neg boost
  rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have key:a=1∧i=0∧R= -1:=by
  clear * - tt pay mm rl hi kk bs neg ha boost
  rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have st:θ=1:=by clear * - pl hu key mm;omega
 clear * - bo key st hθ hq g0 ho hy mm fee
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
end
end Batch68BlockLocal50P

section Batch68Local49R
set_option linter.all false

set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row49R (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4≤ v) :
  0≤3*k-5*Z+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  clear * - hq sharp pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have apr:a%2≤ a:=by clear * - ha; omega
 have cheap : -i≤ o:=by clear * - fee hy ho hi ha; omega
 have sv:0≤7*zd+3*v:=by
  clear * - g0 hz go pay
  by_cases small:g+zd≤1<;>omega
 have gv:3*g-6≤7*zd+3*v:=by clear * - go pay hz; omega
 have node:e=1 → (y=0∧g=0)∨(y=1∧0< g):=by
  intro he
  have:=at_node he
  clear * - this g0
  split at this<;>omega
 by_contra! br
 have pos:0< Z:=by clear * - br hm kk ha dd hi bs apr sv; omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z≤π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - h4 aa; omega
  have mini:2*m+3*a+16*d+13*i-8*b+5*y<5+8*(a%2):=by
   clear * - br sv kk c4; omega
  clear * - mini br c4 hm kd ha fee hy hi bs apr even boost sv tiny fac dd hh kk z0
  have guard:i=1 → y=0 → a>0 → False:=by
   intro ii yy aa
   have nd:0≤ d:=by clear * - ii yy aa fee; omega
   have am:a=1∧m≤2:=by
    clear * - nd ii yy aa mini bs hm
    have:a%2≤1:=by omega
    omega
   have kb:k= -2∨2≤ k:=by clear * - even am kk hm ii; omega
   clear * - br c4 ii yy am kb nd sv bs kk
   omega
  clear * - guard br c4 hm kd ha fee hy hi bs apr even boost sv tiny fac dd hh kk z0
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>first | exact guard (by omega) (by omega) (by omega) | omega | grind (liaSteps:=1500) -ring
 have hg0:Z≤ m+i:=by clear * - h4 mm hi hy; omega
 have tl : -m-i≤T:=by clear * - mm ft hi; omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   clear * - br h hz rl hg0 hm kd ha fee hy hi bs apr even boost sv dd hh kk z0 fac
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>first | omega | (by_cases one:a=1<;>by_cases mm:m=0<;>omega) | grind (liaSteps:=2000) -ring
  ·clear * - h; omega
 have hg:Z+g≤ m+i:=by clear * - gr tl; omega
 by_cases heavy:θ-m<(m+1)/2
 ·obtain ⟨pp,cut⟩:=hard heavy
  have m0:0< m:=by clear * - hu heavy; omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1 → a=0 → 0< D:=by
   intro h a0
   have h1:=boost h a0
   unfold D; clear * - h1; omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
  have du:0≤ D∧0≤ u:=by unfold D u; clear * - low tl; omega
  have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
  have fl:(6*(g%4)+r+2*d+y+i-a-2*u)%8=0:=by
   unfold r u; clear * - pp flat ho hθ; omega
  have pm:a+e-i< r+4*(g%4) → (a+e-i-r)%2=0:=by
   have sg:4*(g%4)≤4*g:=by clear * - g0; omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt; clear * - sg lt; omega)
   unfold r; clear * - h; omega
  have nn:3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*zd+3*v-3*g<0:=by
   unfold r D u; clear * - br gr; omega
  have cap:d≤4∧a≤7∧u≤1∧D≤1 ∧ -4≤ r∧r≤6:=by
   clear * - ha fee hi hy bs du cu nn dd apr gv bt
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>first | omega | (by_cases one:a=1<;>by_cases mm:m=0<;>omega) | grind (liaSteps:=2000) -ring
  let s:=g%4
  have sb:0≤ s∧s≤3:=by unfold s; clear * - g; omega
  have adj:7*(s%2)-3*s≤7*zd+3*v-3*g:=by
   unfold s; clear * - pay hz go; omega
  have force:3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*(s%2)-3*s<0:=by
   clear * - nn adj;omega
  have fl':(6*s+r+2*d+y+i-a-2*u)%8=0:=fl
  have pm':a+e-i< r+4*s → (a+e-i-r)%2=0:=pm
  have d4:d≤4:=cap.1
  have d0 : -1≤ d:=by clear * - hi dd; omega
  clear * - d0 d4 force hi ha hy cu fee dd sb ev fl' pm' bt bs du cap
  clear_value s r D u
  obtain ⟨s0,s3⟩:=sb
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1200) -ring | interval_cases d<;>first | grind (liaSteps:=1000) -ring | interval_cases s<;>omega
 ·clear * - br hg hm kd ha fee hy hi bs apr heavy sv hθ ho g0 kk
  grind (liaSteps:=1600) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end Batch68Local49R

section Batch68Local49Q
set_option linter.all false

set_option maxHeartbeats 1850000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row49Q (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:k%2=0) (flat:(R+T)%2=0) (pay:g-zd-(g-zd)%2≤ v) :
  0≤7*k-4*l-2*Z+2*a+4*d-3*o+25*i-3*b+4*zd+2*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have cheap:a%2≤ d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have budget:0≤2*d+y+i:=by clear * - fee ha hy hi;omega
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  clear * - hq sharp pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have sv:0≤4*zd+2*v:=by
  clear * - g0 hz pay
  by_cases small:g+zd≤1<;>omega
 have gv:2*g-2≤4*zd+2*v:=by clear * - pay hz; omega
 by_contra! br
 have neg:7*k-10*Z+2*a+6*d+y+25*i-3*b+4*zd+2*v<0:=by
  clear * - br rel ho;omega
 have pos:0< Z:=by clear * - neg hm kk ha dd hi hy bs sv; omega
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - tight aa; omega
  have mini:m+2*d+y≤1:=by clear * - neg sv kk c4 fee hi bs; omega
  clear * - neg c4 hm kd ha fee hy hi bs even boost sv fac dd hh kk pos mini
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
   first | omega | grind (liaSteps:=1200) -ring
 have hg0:Z≤ m+i:=by clear * - tight mm hi hy; omega
 have tl : -m-i≤T:=by clear * - mm ft hi; omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   have cap:2*a≤2*m+2*i+4*d+3*y-e:=by clear * - mm hp fac;omega
   have mini:3*m+3*e<7*y:=by clear * - neg h hz rl cap kk sv bs;omega
   clear * - neg h hz rl hg0 hm kd ha fee hy hi bs even boost sv dd hh kk pos fac mini cap
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
    first | omega | grind (liaSteps:=1200) -ring
  ·clear * - h; omega
 have hg:Z+g≤ m+i:=by clear * - gr tl; omega
 by_cases heavy:θ-m<(m+1)/2
 ·obtain ⟨pp,cut⟩:=hard heavy
  have m0:0< m:=by clear * - hu heavy; omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1 → a=0 → 0< D:=by
   intro h a0
   have h1:=boost h a0
   unfold D; clear * - h1; omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
  have du:0≤ D∧0≤ u:=by unfold D u; clear * - kk tl; omega
  let s:=g%2
  have ev:(r+D)%2=0:=by unfold r D; clear * - even; omega
  have fl:(2*s+r+2*d+y+i-a+2*u)%4=0:=by
   unfold s r u; clear * - pp flat ho hθ; omega
  have adj:2*g-2*s≤4*zd+2*v:=by
   unfold s; clear * - pay hz; omega
  have force:7*D-3*r+10*u+2*a+6*d+y+i-3*b-2*s<0:=by
   unfold r D u; clear * - neg gr adj;omega
  have sb:0≤ s∧s≤1:=by unfold s; clear * - g;omega
  have pm:a+e-i< r+4*s → (a+e-i-r)%2=0:=by
   have sg:4*s≤4*g:=by unfold s;clear * - g0;omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt; clear * - sg lt; omega)
   unfold r; clear * - h; omega
  clear * - force hi ha hy cu fee dd sb ev fl pm bt bs du
  clear_value s r D u
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases ss:s=0 <;>
   first | omega | grind (liaSteps:=1200) -ring
 ·clear * - neg hg hm kd ha fee hy hi bs heavy sv hθ ho g0 kk boost even pos
  grind (liaSteps:=1600) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end Batch68Local49Q

section Batch68Local48R
set_option linter.all false

set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row48R (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4≤ v) :
  0≤2*k-3*Z+a+2*d-a%2+8*i-b+2*zd+v:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  clear * - hq sharp pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have apr:a%2≤ a:=by clear * - ha; omega
 have cheap : -i≤ o:=by clear * - fee hy ho hi ha; omega
 have sv:0≤2*zd+v:=by
  clear * - g0 hz go pay
  by_cases small:g+zd≤1<;>omega
 have gv:g-2≤2*zd+v:=by clear * - go pay hz; omega
 have node:e=1 → (y=0∧g=0)∨(y=1∧0< g):=by
  intro he
  have:=at_node he
  clear * - this g0
  split at this<;>omega
 by_contra! br
 have pos:0< Z:=by clear * - br hm kk ha dd hi bs apr sv; omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z≤π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - h4 aa; omega
  clear * - br c4 hm kd ha fee hy hi bs apr even boost sv tiny fac
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>omega
 have hg0:Z≤ m+i:=by clear * - h4 mm hi hy; omega
 have tl : -m-i≤T:=by clear * - mm ft hi; omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   clear * - br h hz rl hg0 hm kd ha fee hy hi bs apr even boost sv
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>omega
  ·clear * - h; omega
 have hg:Z+g≤ m+i:=by clear * - gr tl; omega
 by_cases heavy:θ-m<(m+1)/2
 ·obtain ⟨pp,cut⟩:=hard heavy
  have m0:0< m:=by clear * - hu heavy; omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1 → 0< D:=by
   intro h
   have h1:=boost h (.inr m0)
   unfold D; clear * - h1; omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
  have du:0≤ D∧0≤ u:=by unfold D u; clear * - low tl; omega
  have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
  have fl:(6*(g%4)+r+2*d+y+i-a-2*u)%8=0:=by
   unfold r u; clear * - pp flat ho hθ; omega
  have pm:a+e-i< r+4*(g%4) → (a+e-i-r)%2=0:=by
   have sg:4*(g%4)≤4*g:=by clear * - g0; omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt; clear * - sg lt; omega)
   unfold r; clear * - h; omega
  have nn:2*D-r+3*u+a+2*d-a%2+i-b+2*zd+v-g<0:=by
   unfold r D u; clear * - br gr; omega
  have cap:d≤4∧a≤20∧u=0∧D=0 ∧ -2≤ r∧r≤21:=by
   clear * - ha fee hi hy bs du cu nn dd apr gv bt
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have nd:e=1 → y=0 → g=0∧0< r:=by
   intro ee yy
   have gz:g=0:=by have:=node ee; clear * - this yy; omega
   unfold r; clear * - gz m0; omega
  let s:=g%4
  have sb:0≤ s∧s≤3:=by unfold s; clear * - g; omega
  have adj:2*(s%2)-s≤2*zd+v-g:=by
   unfold s; clear * - pay hz go; omega
  have force : -r+a+2*d-a%2+i+2*(s%2)-s<0:=by
   clear * - nn adj cap bt bs hi; omega
  have nds:e=1 → y=0 → s=0∧0< r:=by
   intro ee yy; unfold s; rw[(nd ee yy).1]; exact ⟨rfl,(nd ee yy).2⟩
  have ev':(r-2*i+2*a)%4=0:=by clear * - ev cap; omega
  have fl':(6*s+r+2*d+y+i-a)%8=0:=by unfold s; clear * - fl cap; omega
  have pm':a+e-i< r+4*s → (a+e-i-r)%2=0:=pm
  have d4:d≤4:=cap.1
  have d0 : -1≤ d:=by clear * - hi dd; omega
  clear * - d0 d4 force nds hi ha hy cu fee dd sb ev' fl' pm'
  clear_value s r
  obtain ⟨s0,s3⟩:=sb
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1200) -ring | interval_cases d<;>first | grind (liaSteps:=1000) -ring | interval_cases s<;>omega
 ·clear * - br hg hm kd ha fee hy hi bs apr heavy sv hθ ho g0
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end Batch68Local48R

section Batch68Local47R
set_option linter.all false

set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s D u:ℤ}
theorem heavy47R (ha:0≤a) (fee:a≤4*d+3*y+i) (hi:0 ≤ i∧i≤e∧e≤1)
  (hy:0≤y∧y≤1) (bs:0≤b∧b ≤ i) (boost:b=1 → a=0 → 0< D)
  (cut:r≤a-y-i∨3*r≤4*d+2-2*e)
  (se:0 ≤ s∧s≤3) (du:0≤D∧0≤u) (even:(r+D-2*i+2*a)%4=0)
  (flat:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (pm:a+e-i< r+4*s → (a+e-i-r)%2=0)
  (node:e=1 → y=0 → s=0∧0< r)
  (first:s=1 → 10*D-4*r+14*u+3*a+6*d-a%2-2*b < -2)
  (left:10*D-4*r+14*u+3*a+6*d-a%2-2*b<2*s)
  (right:10*D-4*r+14*u+3*a+6*d-a%2-2*b<2*(4-s)) :
  False:=by
 have top:10*D-4*r+14*u+3*a+6*d-a%2-2*b<4:=by
  clear * - left right; omega
 have blo : -i≤d:=by clear * - ha fee hy hi; omega
 have apr:a%2≤ a:=by clear * - ha; omega
 have snd:y=0 → (i=0∨(s=0∧0< r)):=by
  intro yy
  by_cases h:e=1
  ·exact Or.inr (node h yy)
  ·left; clear * - h hi; omega
 have ss:s=0∨s=1∨s=2∨s=3:=by clear * - se; omega
 clear node
 rcases cut with h|h
 ·have cap:d≤2∧a≤12∧u=0∧D=0 ∧ -3≤ r∧r≤12:=by
   clear * - ha fee hi hy bs du h top blo apr
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have de:d= -1∨d=0∨d=1∨d=2:=by clear * - cap blo hi; omega
  clear pm
  rcases ss with ns|ns|ns|ns<;>by_cases yi:y=0<;>by_cases ii:i=0 <;>
   rcases de with de|de|de|de<;>grind (liaSteps:=980) -ring
 ·have cap:d≤12∧a≤1∧u=0∧D=0 ∧ -3≤ r∧r≤18:=by
   clear * - ha fee hi hy bs du h top blo apr
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have exc:e=0 → a=1 → r=2 → False:=by
   intro ee aa rr
   have q:=pm (by clear * - ee aa rr hi se; omega)
   clear * - q ee aa rr hi; omega
  have de:d= -1∨d=0∨d=1∨d=2∨3≤ d:=by clear * - blo hi; omega
  clear pm
  rcases ss with ns|ns|ns|ns<;>by_cases yi:y=0<;>by_cases ii:i=0 <;>
   by_cases aa:a=0<;>first | grind (liaSteps:=1450) -ring | omega
end
theorem row47R (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4≤ v) :
  0≤10*k-2*l-10*Z+3*a+6*d-2*o-a%2+34*i-2*b+4*zd+2*v+H:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  clear * - hq sharp pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have hr:0≤v+2*zd∧g-2≤v+2*zd∧g-g%4≤v+2*zd∧g+g%4-4≤v+2*zd:=by
  clear * - g0 go pay hz
  by_cases q:g%4=3<;>omega
 have apr:a%2≤ a:=by clear * - ha; omega
 have cheap : -i≤ o:=by clear * - fee hy ho hi ha; omega
 by_contra! bad
 have br:10*k-14*Z+3*a+6*d-a%2+34*i-2*b<0:=by
  clear * - bad hn hr rel; omega
 have pos:0< Z:=by
  clear * - br hm kk ha dd hi bs apr even boost fee hy
  by_cases ii:i=0<;>by_cases aa:a=0<;>omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z≤π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 have parity:=p.parity37
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - h4 aa; omega
  clear * - c4 br ha fee hy hi hm kd bs dd low pos even boost
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
   by_cases a1:a=1<;>first | grind (liaSteps:=1700) -ring | omega
 ·have hg0:Z≤ m+i:=by clear * - h4 mm hi hy; omega
  have right:Z+g≤ -T:=by
   rcases le_max_iff.mp h1 with h|h
   ·exfalso
    have sl:Z≤ -R:=by clear * - h hz; omega
    have cap:m≤10∧k+2*i≤12∧o≤10∧a≤20:=by
     clear * - br sl rl low hm hi bs cheap ha fee ho hy apr hg0; omega
    clear * - cap br sl hg0 rl kd hm hi bs cheap ha fee ho hy apr even one boost pos
    by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
     grind (liaSteps:=2600) -ring
   ·clear * - h; omega
  have tl : -m-i≤T:=by clear * - mm ft hi; omega
  have hg:Z+g≤ m+i:=by clear * - right tl; omega
  by_cases heavy:θ-m<(m+1)/2
  ·obtain ⟨pp,cut⟩:=hard heavy
   have m0:0< m:=by clear * - hu heavy; omega
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1 → a=0 → 0< D:=by
    intro h q
    have h1:=boost h q
    unfold D; clear * - h1; omega
   have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
   have se:0≤ s∧s≤3:=by unfold s; clear * - g; omega
   have du:0≤ D∧0≤ u:=by unfold D u; clear * - low tl; omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u; clear * - pp flat ho hθ; omega
   have pm:a+e-i< r+4*s → (a+e-i-r)%2=0:=by
    have sg:4*s≤4*g:=by unfold s; clear * - g0; omega
    intro lt
    have h:=parity m0 (by unfold r at lt; clear * - sg lt; omega)
    unfold r; clear * - h; omega
   have nd:e=1 → y=0 → s=0∧0< r:=by
    intro ee yy
    have z:g=0:=by have:=at_node ee; clear * - this yy g0; split at this<;>omega
    unfold r s; clear * - z m0; omega
   have hfirst:s=1 → g+1≤v+2*zd:=by
    unfold s
    clear * - g0 go pay hz
    intro hs
    by_cases zz:zd≤1<;>omega
   apply heavy47R ha fee hi hy bs bt cu se du ev fl pm nd
   ·intro hs
    have hs1:=hfirst hs
    unfold r D u; clear * - bad hn rel hs1 right; omega
   ·unfold r s D u; clear * - bad hn rel hr right; omega
   ·unfold r s D u; clear * - bad hn rel hr right; omega
  ·have r0:(m+1)/2-i≤ a+2*R:=by clear * - pl heavy; omega
   have cap:m≤16∧k+2*i≤18∧a≤8∧g≤6:=by
    clear * - hg low hm bs hi ha hy ho hθ heavy r0 br g0 pos
    by_cases it:i=0<;>by_cases aa:a=0<;>omega
   have yi:i=1 → y=1 → 0< g:=by
    intro ii yt
    have:=at_node (by clear * - hi ii; omega)
    clear * - this yt
    split at this<;>omega
   clear * - yi cap hg right tl hm bs hi ha hy ho hθ heavy r0 br g0 pos flat even one boost fee kd rl
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0 <;>
    grind (liaSteps:=11000) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end Batch68Local47R
