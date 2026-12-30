import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem O39 (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→(a=0∨0<m)→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (go:(g-zd)%4=0)
  (AAo:0≤3*k-l-2*Z+a+4*d-2*o+9*i+zd):
  0≤3*k-l-2*Z+a+6*d-3*o+(a%2)+10*i-2*b+2*zd:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a≤4*d+3*y+i:=OC fac hh
 have dd: -i≤d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 have AD1:4*Z≤KZ+1-y:=by
  by_cases hz:0<Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 by_contra! KG
 have A3R:i=1∧e=1∧b=1∧y=1∧zd=0∧a%2=0∧3*k+a+7=l+2*Z:=by
  clear * - even KG AAo ho hi hy hz par bs
  omega
 obtain ⟨i1,e1,b1,y1,zd0,ae,goal⟩:=A3R
 have high:4≤g:=by
  have:=AcL e1
  clear * - go y1 zd0 this
  split at this<;>omega
 have K3:m-1≤k:=by
  by_cases mm:0<m
  ·have:=Ov b1 (.inr mm)
   exact OC this i1
  clear * - mm kk i1 hm even ae;omega
 have K4: -1≤o:=OE ho dd i1 y1
 have O1:3*k+a+7+o≤4*Z:=OC goal rel
 have kn:0≤k:=OD even K3 hm
 have AVB:KZ=4*m+3:=by
  clear * - O1 K3 AD1 hp e1 i1 y1 hh hm K4 kn
  omega
 have tlo: -m-1≤T:=OC AVB ft
 have pos:0<Z:=OF O1 K3 hm ha K4
 have alt:=(pc pos).1
 have gm:a+o+4*g≤m:=by
  clear * - alt zd0 rl i1 tlo O1 K3 hm ha K4 high AD1 AVB y1
  omega
 have low:θ-m<(m+1)/2:=OF hθ gm ha hm high
 have eq:=po low
 clear * - low eq WW hθ hq ho gm hm ha e1 i1 y1 K4 high
 by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem O38 (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→(a=0∨0<m)→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (eq:2*U=R-T) (KX:T+U-U%2≤v)
  (je:(o-l+2*zd-2*a)%4=0) (go:(g-zd)%2=0):
  0≤9*k-l-2*Z+3*a+3*d-2*o-(a%2)+33*i-5*b+zd+8*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a≤4*d+3*y+i:=OC fac hh
 have dd: -i≤d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 have AD1:4*Z≤KZ+1-y:=by
  by_cases hz:0<Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have sq:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hm hh hp
 have vv: -KZ-1≤4*v:=by
  clear * - ft ro eq hi KX
  by_cases su:U<0<;>omega
 by_contra! neg
 have KG:9*k-4*Z+3*a+d-y-(a%2)+33*i-5*b+zd+8*v<0:=by
  exact OD neg rel ho
 have k2:k%2=0:=OB even
 have od:a%2≤1:=by omega
 have eb:e=0∨e=1:=OB hi
 have ib:i=0∨i=1:=OB hi
 have yb:y=0∨y=1:=OB hy
 by_cases At3:KZ≤2*m+a+3*i
 ·have key:m=0∧k= -2*i:=by
   clear * - AD1 KG At3 vv kk k2 od bs dd hi hz hm;omega
  have low:4*v≥ -a-3*i∧4*Z≤a+3*i∧a%2=i:=by
   clear * - At3 key even vv AD1 hy hi;omega
  have dn:0≤d:=OF low MO hy hi ha
  have oY:d=0∧zd=0∧y=1∧a+3*i=4*Z∧l=2*Z-o:=by
   clear * - neg low ho key hz bs hy dn rel
   omega
  clear * - neg low MO rel ho key dn hi hz bs ib oY ha je
  rcases ib with rfl|rfl<;>omega
 have AVB:=sq.resolve_left At3
 have pm:0<m:=OE AVB At3 ha hi
 have tt: -m-i≤T:=OD AVB ft hi
 have zz:Z≤m+i:=OE AVB AD1 hi hy
 have X7:4*R+4*T-8≤8*v:=OC eq KX
 have top:k+2*i=m:=by
  clear * - KG kk X7 zz tt rl az dd hi hy bs hz AD1 AVB
  by_cases dn:d<0<;>omega
 have eb0:b=0:=by
  clear * - Ov bs top hm hi hp AVB ha;omega
 have rem:4*(m+i-Z)+(4*R+m+2*i+2*a)+4*(T+m+i)+a-a%2+d-y+5*i+zd<8:=by
  exact OE top X7 KG eb0
 have rr4:(4*R+m+2*i+2*a)%4=0:=OC top even
 have two:m≥2:=OD top pm even
 have A5B:a=1→i=0→y=1→0<g:=by
  intro h h0 y1
  have e1:e=1:=by
   by_contra mn
   have:=pe pm (OF two h h0 mn hi)
   clear * - this even top h h0 mn hi;omega
  have:=AcL e1
  clear * - this y1;split at this<;>omega
 have vb: -m-i≤v:=OD AVB vv hi
 have alt:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases pos:0<Z
  ·have:=(pc pos).1
   exact OC this hz
  ·clear * - pos z0;omega
 have nd:0≤d-y+5*i+zd+a-a%2:=by
  by_contra! low
  have c0:i=0∧y=1∧a≤1∧d=0∧zd=0:=by
   clear * - low az dd hi hy hz od;omega
  have gr0:g≥2:=by
   by_contra! gn
   have gZ:g=0:=OE c0 go g0 gn
   have K6:a=1:=by clear * - c0 two hu hθ ho gZ top even ha;omega
   exact gn.not_ge (by have:=A5B K6 c0.1 c0.2.1; clear * - this gZ;omega)
  rcases alt with z|zr|zt
  ·have lm:m=2∧T= -m∧4*R+m+2*a=0:=by
    clear * - z c0 rem rl tt az two;omega
   exact OE lm eq ha c0
  ·have uu:m=2∧a=1:=by
    clear * - c0 zr rl rem az two ha tt top even;omega
   have ne:R≥0:=by clear * - uu c0 pl gr0 hθ ho;omega
   clear * - c0 rem rl zr ne uu tt;omega
  ·have eq0:g=2∧4*R+m+2*a=0∧T= -m:=by
    clear * - c0 zt rl rem gr0 az tt;omega
   have lo:θ=5:=OE hθ ho c0 eq0
   by_cases over:θ-m<(m+1)/2
   ·have:=po over
    clear * - this c0 eq0 lo eq ha;omega
   clear * - over two c0 eq0 lo top even ha eq;omega
 have mid:m+2*i+2*a<4*Z:=OF nd top KG eb0 vb
 have gr:Z+g+T≤0:=by
  have:=(pc (OE ha hm hi mid)).1
  exact OE this mid rl hz
 let w:=4*R+m+2*i+2*a
 have wn:0≤ w:=by unfold w;clear * - rl;omega
 have fb:w+4*(m+i-Z)+4*(T+m+i)+5*i+a-a%2+d-y+zd<8*(U%2):=by
  unfold w
  clear * - KG top eq KX eb0
  omega
 have clean:T= -m-i∧U%2=1∧w≤7∧Z≥m+i-1∧g≤1:=by
  clear * - fb wn nd gr tt zz g0
  clear_value w
  omega
 obtain ⟨td,eq1,w7,zt,g1⟩:=clean
 have ww:w=0∨w=4:=by clear * - wn w7 rr4;unfold w at *;omega
 have sh:(w+3*m+2*i-2*a)%16=8:=by unfold w; clear * - eq1 eq td;omega
 have pr:(2*m≤w∧3*m≤4*d+2*y+4*g)∨4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have eq:=po q
   right; clear * - eq hθ ho;omega
  ·left;clear * - q pl ho hθ;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i≤0∨2*y-8*g-w+2*m+2*e-2≤0:=by
  unfold w
  clear * - WW hq hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    exact OB pos
   omega
  ·left;omega
 have K2:w+4*(m+i-Z)+5*i+a-a%2+d-y+zd+(2*Z-o-l)<8:=by
  unfold w;clear * - neg eq KX td top eb0 ho;omega
 have mg:g+Z≤m+i:=OC gr td
 have front:i=1→y=1→g>0:=by
  intro u v
  have:=AcL (OC u hi)
  clear * - this v;split at this<;>omega
 clear * - front K2 A5B mg zz ww sh pr sx two je go rel ha hz dd od az hi hy MO g0 ho g1
 clear_value w
 rcases ww with rfl|rfl
 ·have eqm:4*d+2*y+4*g=m:=OC pr two
  have gg:g=0∨g=1:=OC g0 g1
  rcases gg with rfl|rfl
  ·have K5:a=4*d+3*y+i:=by clear * - eqm sx hy two hi MO;omega
   have hd:d≥2:=by clear * - K5 eqm sh hy hi dd;omega
   clear * - hd K5 K2 zz hi hy hz rel od;omega
  ·have sm:i=0∧d≤4∧a≤3:=by
    clear * - K2 go rel mg od az dd hz hi hy;omega
   have alt:a=4*d+3*y∨(y=0∧d=0):=by
    clear * - eqm sm sx MO hi dd hy;omega
   clear * - eqm sm alt sh hy hi dd MO ha;omega
 ·have sm:i=0∧a≤5∧g=0:=by
   clear * - K2 go rel mg zz od az dd hz hi hy g0 front;by_cases gg:g=0<;>omega
  have em:m=2:=by
   clear * - K2 rel zz sm pr sx two hz dd hi hy od
   omega
  have ea:a=1:=OE sh sm em ha
  have ey:y=0:=OE A5B sm hy ea
  have d2:2≤d:=OE em sm pr ey
  clear * - em sm ey ea d2 je go hz ho rel zz K2;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem LYU (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→(a=0∨0<m)→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:k%2=0) (KX:R+T-(R+T)%2≤v):
  0≤6*k+3*a-(a%2)+20*i-2*b+4*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a≤4*d+3*y+i:=OC fac hh
 have dd: -i≤d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 have AD1:4*Z≤KZ+1-y:=by
  by_cases hz:0<Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have sq:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hm hh hp
 rcases sq with At3|AVB
 ·have vv: -2*KZ-2≤4*v:=OE ft ro hi KX
  clear * - At3 vv hm kk ha az hi bs ft ro KX Ov
  by_cases mm:1≤m
  ·omega
  by_cases aa:2≤a
  ·omega
  interval_cases a<;>rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have tt: -m-i≤T:=OD AVB ft hi
 have vv: -5*m-6*i-2*a-4≤4*v:=OD tt rl KX
 by_contra! neg
 have MG:m≤3:=by clear * - vv neg kk bs ha az;omega
 have K7:m=0∨m=2:=by clear * - vv neg kd bs ha az MG hm; omega
 obtain mm|mm:=K7
 ·have aa:a=0:=OF hp AVB mm hi ha
  clear * - tt KX aa mm rl hi kk bs neg Ov
  rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have key:a=1∧i=0∧R= -1:=by
  clear * - tt KX mm rl hi kk bs neg ha Ov
  rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have st:θ=1:=OE pl hu key mm
 clear * - bo key st hθ hq g0 ho hy mm MO
 omega
