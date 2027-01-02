import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma jb2 (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (n:e=1->y=(if 0<g then 1 else 0))
  (wa:l<=2*Z-o) (F:l%2=y) (z0:0<=Z)
  (lI:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (wc:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wd:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (we:b=1->a=1->k= -2->0<=R)
  (B:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (q:(k+2*a)%4=0) (go:(g-zd)%4=0)
  (A:0<=3*k-l-2*Z+a+4*d-2*o+9*i+zd):
  0<=3*k-l-2*Z+a+6*d-3*o+(a%2)+10*i-2*b+2*zd:=by
 subst G j
 have z:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have M:=p.second_factor
 have w:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have I:=p.wronskian
 have hq:=p.second_wronskian
 have E:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have N:0<=y/\y<=1:=by have:=p.source;clear*-this;omega
 have W:0<=i/\i<=e/\e<=1:=by have:=p.site;clear*-this;omega
 have U:a+h=4*d+3*y:=by clear*-hf M;omega
 have V:a<=4*d+3*y+i:=by clear*-U hh;omega
 have dd: -i<=d:=by clear*-V z W N;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-z;omega
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu w;omega
 have h4:0< Z->4*Z≤π₀+1-y:=by
  intro v
  have:=(pc v).2
  clear*-this ft E N;omega
 have u:4*Z≤π₀+1-y:=by
  by_cases E:0< Z
  ·exact h4 E
  ·clear*-E hp N z W;omega
 by_contra! P
 have t:i=1/\e=1/\b=1/\y=1/\zd=0/\a%2=0/\3*k+a+7=l+2*Z:=by
  clear*-q P A M W N E F bs
  omega
 obtain⟨C,S,b1,K,L,ae,D⟩:=t
 have s:4<=g:=by
  have:=n S
  clear*-go K L this
  split at this<;>omega
 have c:m-1<=k:=by
  by_cases mm:0< m
  ·have:=lI b1 (.inr mm)
   clear*-this C;omega
  clear*-mm kk C w q ae;omega
 have f: -1<=o:=by clear*-M dd C K;omega
 have x:3*k+a+7+o<=4*Z:=by clear*-D wa;omega
 have kn:0<=k:=by clear*-q c w;omega
 have r:π₀=4*m+3:=by
  clear*-x c u hp S C K hh w f kn
  omega
 have wb: -m-1<=T:=by clear*-r ft;omega
 have v:0< Z:=by clear*-x c w z f;omega
 have O:=(pc v).1
 have gm:a+o+4*g<=m:=by
  clear*-O L rl C wb x c w z f s u r K
  omega
 have J:θ-m<(m+1)/2:=by clear*-I gm z w s;omega
 have eq:=po J
 clear*-J eq B I hq M gm w z S C K f s
 by_cases v:0≤θ-(m+1)/2-a-e+i<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma jb1 (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (E:e=1->y=(if 0<g then 1 else 0))
  (B:l<=2*Z-o) (wx:l%2=y) (z0:0<=Z)
  (lI:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (wt:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wu:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wv:b=1->a=1->k= -2->0<=R)
  (wj:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (s:(k+2*a)%4=0) (eq:2*U=R-T) (pay:T+U-U%2<=v)
  (je:(o-l+2*zd-2*a)%4=0) (go:(g-zd)%2=0):
  0<=9*k-l-2*Z+3*a+3*d-2*o-(a%2)+33*i-5*b+zd+8*v:=by
 subst G j
 have J:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have M:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have N:=p.wronskian
 have hq:=p.second_wronskian
 have I:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have x:0<=y/\y<=1:=by have:=p.source;clear*-this;omega
 have n:0<=i/\i<=e/\e<=1:=by have:=p.site;clear*-this;omega
 have wr:a+h=4*d+3*y:=by clear*-hf M;omega
 have K:a<=4*d+3*y+i:=by clear*-wr hh;omega
 have dd: -i<=d:=by clear*-K J n x;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-J;omega
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu hm;omega
 have h4:0< Z->4*Z≤π₀+1-y:=by
  intro O
  have:=(pc O).2
  clear*-this ft I x;omega
 have C:4*Z≤π₀+1-y:=by
  by_cases I:0< Z
  ·exact h4 I
  ·clear*-I hp x J n;omega
 have sq:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-hm hh hp;omega
 have vv: -π₀-1<=4*v:=by
  clear*-ft ro eq n pay
  by_cases su:U<0<;>omega
 by_contra! wc
 have P:9*k-4*Z+3*a+d-y-(a%2)+33*i-5*b+zd+8*v<0:=by
  clear*-wc B M;omega
 have k2:k%2=0:=by clear*-s;omega
 have od:a%2<=1:=by omega
 have eb:e=0\/e=1:=by clear*-n;omega
 have ib:i=0\/i=1:=by clear*-n;omega
 have yb:y=0\/y=1:=by clear*-x;omega
 by_cases A:π₀<=2*m+a+3*i
 ·have wi:m=0/\k= -2*i:=by
   clear*-C P A vv kk k2 od bs dd n I hm;omega
  have W:4*v≥ -a-3*i/\4*Z<=a+3*i/\a%2=i:=by
   clear*-A wi s vv C x n;omega
  have dn:0<=d:=by clear*-W K x n J;omega
  have wp:d=0/\zd=0/\y=1/\a+3*i=4*Z/\l=2*Z-o:=by
   clear*-wc W M wi I bs x dn B
   omega
  clear*-wc W K B M wi dn n I bs ib wp J je
  rcases ib with rfl|rfl<;>omega
 have r:=sq.resolve_left A
 have pm:0< m:=by clear*-r A J n;omega
 have tt: -m-i<=T:=by clear*-r ft n;omega
 have zz:Z<=m+i:=by clear*-r C n x;omega
 have F:4*R+4*T-8<=8*v:=by clear*-eq pay;omega
 have t:k+2*i=m:=by
  clear*-P kk F zz tt rl az dd n x bs I C r
  by_cases dn:d<0<;>omega
 have wa:b=0:=by
  clear*-lI bs t hm n hp r J;omega
 have wd:4*(m+i-Z)+(4*R+m+2*i+2*a)+4*(T+m+i)+a-a%2+d-y+5*i+zd<8:=by
  clear*-t F P wa;omega
 have ws:(4*R+m+2*i+2*a)%4=0:=by clear*-t s;omega
 have D:m>=2:=by clear*-t pm s;omega
 have S:a=1->i=0->y=1->0< g:=by
  intro h h0 y1
  have e1:e=1:=by
   by_contra mn
   have:=pe pm (by clear*-D h h0 mn n;omega)
   clear*-this s t h h0 mn n;omega
  have:=E e1
  clear*-this y1;split at this<;>omega
 have vb: -m-i<=v:=by clear*-r vv n;omega
 have wf:Z=0\/Z≤ -R\/Z≤ -g-T:=by
  by_cases O:0< Z
  ·have:=(pc O).1
   clear*-this I;omega
  ·clear*-O z0;omega
 have nd:0<=d-y+5*i+zd+a-a%2:=by
  by_contra! W
  have L:i=0/\y=1/\a<=1/\d=0/\zd=0:=by
   clear*-W az dd n x I od;omega
  have wl:g>=2:=by
   by_contra! gn
   have gZ:g=0:=by clear*-L go g0 gn;omega
   have wo:a=1:=by clear*-L D hu N M gZ t s J;omega
   exact gn.not_ge (by have:=S wo L.1 L.2.1;clear*-this gZ;omega)
  rcases wf with z|zr|zt
  ·have lm:m=2/\T= -m/\4*R+m+2*a=0:=by
    clear*-z L wd rl tt az D;omega
   clear*-lm eq J L;omega
  ·have uu:m=2/\a=1:=by
    clear*-L zr rl wd az D J tt t s;omega
   have ne:R>=0:=by clear*-uu L pl wl N M;omega
   clear*-L wd rl zr ne uu tt;omega
  ·have wh:g=2/\4*R+m+2*a=0/\T= -m:=by
    clear*-L zt rl wd wl az tt;omega
   have lo:θ=5:=by clear*-N M L wh;omega
   by_cases we:θ-m<(m+1)/2
   ·have:=po we
    clear*-this L wh lo eq J;omega
   clear*-we D L wh lo t s J eq;omega
 have wm:m+2*i+2*a<4*Z:=by clear*-nd t P wa vb;omega
 have gr:Z+g+T<=0:=by
  have:=(pc (by clear*-J hm n wm;omega)).1
  clear*-this wm rl I;omega
 let w:=4*R+m+2*i+2*a
 have wn:0<=w:=by unfold w;clear*-rl;omega
 have fb:w+4*(m+i-Z)+4*(T+m+i)+5*i+a-a%2+d-y+zd<8*(U%2):=by
  unfold w
  clear*-P t eq pay wa
  omega
 have wg:T= -m-i/\U%2=1/\w<=7/\Z>=m+i-1/\g<=1:=by
  clear*-fb wn nd gr tt zz g0
  clear_value w
  omega
 obtain⟨td,wq,w7,zt,g1⟩:=wg
 have ww:w=0\/w=4:=by clear*-wn w7 ws;unfold w at *;omega
 have sh:(w+3*m+2*i-2*a)%16=8:=by unfold w;clear*-wq eq td;omega
 have pr:(2*m<=w/\3*m<=4*d+2*y+4*g)\/4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have eq:=po q
   right;clear*-eq N M;omega
  ·left;clear*-q pl M N;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i<=0\/2*y-8*g-w+2*m+2*e-2<=0:=by
  unfold w
  clear*-wj hq N M
  by_cases O:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear*-O;omega
   omega
  ·left;omega
 have f:w+4*(m+i-Z)+5*i+a-a%2+d-y+zd+(2*Z-o-l)<8:=by
  unfold w;clear*-wc eq pay td t wa M;omega
 have mg:g+Z<=m+i:=by clear*-gr td;omega
 have V:i=1->y=1->g>0:=by
  intro u v
  have:=E (by clear*-u n;omega)
  clear*-this v;split at this<;>omega
 clear*-V f S mg zz ww sh pr sx D je go B J I dd od az n x K g0 M g1
 clear_value w
 rcases ww with rfl|rfl
 ·have wb:4*d+2*y+4*g=m:=by clear*-pr D;omega
  have gg:g=0\/g=1:=by clear*-g0 g1;omega
  rcases gg with rfl|rfl
  ·have wk:a=4*d+3*y+i:=by clear*-wb sx x D n K;omega
   have hd:d>=2:=by clear*-wk wb sh x n dd;omega
   clear*-hd wk f zz n x I B od;omega
  ·have sm:i=0/\d<=4/\a<=3:=by
    clear*-f go B mg od az dd I n x;omega
   have wf:a=4*d+3*y\/(y=0/\d=0):=by
    clear*-wb sm sx K n dd x;omega
   clear*-wb sm wf sh x n dd K J;omega
 ·have sm:i=0/\a<=5/\g=0:=by
   clear*-f go B mg zz od az dd I n x g0 V;by_cases gg:g=0<;>omega
  have em:m=2:=by
   clear*-f B zz sm pr sx D I dd n x od
   omega
  have ea:a=1:=by clear*-sh sm em J;omega
  have ey:y=0:=by clear*-S sm x ea;omega
  have d2:2<=d:=by clear*-em sm pr ey;omega
  clear*-em sm ey ea d2 je go I M B zz f;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma gby (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (u:0<=b/\b<=i) (t:e=1->y=(if 0<g then 1 else 0))
  (wf:l<=2*Z-o) (we:l%2=y) (z0:0<=Z)
  (lI:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (wb:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wc:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wd:b=1->a=1->k= -2->0<=R)
  (U:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (wa:k%2=0) (pay:R+T-(R+T)%2<=v):
  0<=6*k+3*a-(a%2)+20*i-2*b+4*v:=by
 subst G j
 have n:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have C:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have O:=p.wronskian
 have hq:=p.second_wronskian
 have E:=p.denominator
 have N:=p.quartic
 have B:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have D:0<=y/\y<=1:=by have:=p.source;clear*-this;omega
 have q:0<=i/\i<=e/\e<=1:=by have:=p.site;clear*-this;omega
 have M:a+h=4*d+3*y:=by clear*-hf ho;omega
 have w:a<=4*d+3*y+i:=by clear*-M hh;omega
 have dd: -i<=d:=by clear*-w n q D;omega
 have I:m-2*i<=k:=by clear*-kd;omega
 have K:a%2<=a:=by clear*-n;omega
 have S: -m-2*i-2*a<=4*R:=by clear*-pl hu C;omega
 have h4:0< Z->4*Z≤π₀+1-y:=by
  intro P
  have:=(pc P).2
  clear*-this B E D;omega
 have V:4*Z≤π₀+1-y:=by
  by_cases E:0< Z
  ·exact h4 E
  ·clear*-E N D n q;omega
 have sq:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-C hh N;omega
 rcases sq with r|c
 ·have J: -2*π₀-2<=4*v:=by clear*-B ro q pay;omega
  clear*-r J C I n K q u B ro pay lI
  by_cases s:1<=m
  ·omega
  by_cases F:2<=a
  ·omega
  interval_cases a<;>rcases(show i=0\/i=1 by omega) with x|x<;>omega
 have W: -m-i<=T:=by clear*-c B q;omega
 have J: -5*m-6*i-2*a-4<=4*v:=by clear*-W S pay;omega
 by_contra! f
 have L:m<=3:=by clear*-J f I u n K;omega
 have A:m=0\/m=2:=by clear*-J f kd u n K L C;omega
 obtain s|s:=A
 ·have F:a=0:=by clear*-N c s q n;omega
  clear*-W pay F s S q I u f lI
  rcases(show i=0\/i=1 by omega) with x|x<;>omega
 have z:a=1/\i=0/\R= -1:=by
  clear*-W pay s S q I u f n lI
  rcases(show i=0\/i=1 by omega) with x|x<;>omega
 have st:θ=1:=by clear*-pl hu z s;omega
 clear*-bo z st O hq g0 ho D s w
 omega
