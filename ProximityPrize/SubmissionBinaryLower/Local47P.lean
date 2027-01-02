import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
lemma mlp (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (L:e=1->y=(if 0<g then 1 else 0))
  (wf:l<=2*Z-o) (we:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wb:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wc:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wd:b=1->a=1->k= -2->0<=R)
  (t:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (c:(k+2*a)%4=0) (eq:2*U=R-T) (pay:T+U-U%2<=v):
  0<=3*k-4*Z+2*a+2*d-4*(a%2)+12*i:=by
 subst G j
 have u:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have O:=p.second_factor
 have E:=p.plane
 have hu:=p.plane_upper
 have F:=p.determinant
 have hl:=p.OU
 have I:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have W:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have x:0<=y/\y<=1:=by have:=p.source;omega
 have w:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have V:a+h=4*d+3*y:=by clear*-hf O;omega
 have f:a<=4*d+3*y+i:=by clear*-V hh;omega
 have M: -i<=d:=by clear*-f u w x;omega
 have P:m-2*i<=k:=by clear*-F;omega
 have az:a%2<=a:=by clear*-u;omega
 have D:a%2<=d+y+i:=by clear*-f u w x;omega
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu E;omega
 have h4:0< Z->4*Z≤π₀+1-y:=by
  intro s
  have:=(pc s).2
  clear*-this W hz x;omega
 have A:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear*-hp u w x q;omega
 have sq:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-E hh hp;omega
 have k2:k%2=0:=by clear*-c;omega
 rcases sq with J|r
 ·clear*-P k2 c A J w x az D f M u E
  grind (liaSteps:=2400) -ring
 have S:Z=0\/Z≤ -R\/Z≤ -g-T:=by
  by_cases s:0< Z
  ·have:=(pc s).1
   clear*-this hz;omega
  ·clear*-z0 s;omega
 rcases S with z|zr|zt
 ·clear*-z P k2 c w x f M u E
  grind (liaSteps:=2400) -ring
 ·have N:4*Z<=m+2*i+2*a:=by clear*-zr rl;omega
  clear*-N w x f M u E F c
  grind (liaSteps:=3200) -ring
 have wa: -m-i<=T:=by clear*-r W w;omega
 have N:Z<=m+i-g:=by clear*-wa zt;omega
 have n:3*m<=4*d+2*y+4*g ∨
   m+y+i-a<=4*g\/m+(m+1)/2+e<=6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear*-this t I hq O
   by_cases s:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear*-up I O;omega
 by_contra! C
 have B:4*g+2*a+2*d+2*i+1<=m+4*(a%2):=by
  clear*-C P N;omega
 have K:a<=4/\d<=5/\k+2*i<=m+2:=by
  clear*-C P N B n w x M u E g0
  grind (liaSteps:=4000) -ring
 clear*-C A n N B K w x f M u E F c pe I hq O po pl W r t zt g0
 grind (liaSteps:=8500) (splits:=40) -ring
end
section
lemma hRH (p:Rows) (S:0<=g) (gg:g=G) (yy:y=j)
  (O:0<=b/\b<=i) (P:e=1->y=(if 0<g then 1 else 0))
  (wj:l<=2*Z-o) (wi:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (we:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wg:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wh:b=1->a=1->k= -2->0<=R)
  (I:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (s:(k+2*a)%4=0) (eq:2*U=R-T) (pay:T+U-U%2<=v):
  0<=21*k-20*Z+6*a+4*d+68*i-4*b+8*v:=by
 subst G j
 have M:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have V:=p.second_factor
 have L:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have N:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have B:0<=y/\y<=1:=by have:=p.source;omega
 have x:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have wb:a+h=4*d+3*y:=by clear*-hf V;omega
 have u:a<=4*d+3*y+i:=by clear*-wb hh;omega
 have dd: -i<=d:=by clear*-u M x B;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-M;omega
 have wa:a%2<=d+y+i:=by clear*-u M x B;omega
 have F: -m-2*i-2*a<=4*R:=by clear*-pl hu L;omega
 have h4:0< Z->4*Z≤π₀+1-y:=by
  intro W
  have:=(pc W).2
  clear*-this ft hz B;omega
 have A:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear*-hp M x B q;omega
 have sq:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-L hh hp;omega
 have k2:k%2=0:=by clear*-s;omega
 have c:4*R+4*T-8<=8*v:=by clear*-pay eq;omega
 have bt:a=0->b<=k+2*i-m:=by clear*-kk lI x O;omega
 by_contra! z
 rcases sq with D|r
 ·have E:k+2*i=m/\(m=0\/m=2):=by
   clear*-z kk A ft ro c D u x B O k2 L
   omega
  clear*-z E A ft ro c D u x B O M eq pay s bt
  obtain⟨wf,w|w⟩:=E<;>subst m<;>rcases(show i=0\/i=1 by clear*-x;omega) with rfl|rfl <;>
   grind (liaSteps:=3400) -ring
 have J: -m-i<=T:=by clear*-r ft x;omega
 have zz:Z<=m+i:=by clear*-r A x B;omega
 have nz:0< Z:=by
  clear*-z kk F c J x B dd M L O k2 ro r bt eq pay s
  grind (liaSteps:=2300) -ring
 have C:Z≤ -R\/Z≤ -g-T:=by
  have:=(pc nz).1
  clear*-this hz;omega
 have n:3*m<=4*d+2*y+4*g ∨
   m+y+i-a<=4*g\/m+(m+1)/2+e<=6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear*-this I N hq V
   by_cases W:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear*-up N V;omega
 have ru:4*R>=4*d+2*y+4*g-2*m-2*i-2*a\/4*R>=m-2*i-2*a:=by
  clear*-po pl V N
  by_cases up:θ-m<(m+1)/2<;>omega
 have K:k+2*i=m:=by
  clear*-z kk F c J zz C n ru x B dd M L O k2 S
  grind (liaSteps:=3500) -ring
 have f:0<=a/\a<=6 ∧ -1<=d/\d<=7:=by
  clear*-z K F c J zz C n ru x B dd M L O S u s
  grind (liaSteps:=4400) -ring
 have t:m+i-1<=Z ∧ -m-i<=T/\k%2=0:=by
  clear*-z K f F c J zz C n ru x B dd M L O S u s
  grind (liaSteps:=2800) -ring
 have gf:0<=g/\(g<=1\/Z≤ -R):=by
  clear*-t C S;omega
 have ms:m<=14:=by
  clear*-n f t gf F u x B L
  grind (liaSteps:=2600) -ring
 clear*-ms z K f c J zz C n ru x B u L O S s pe eq pay bt I V N hq po pl A r t gf
 obtain⟨nm,am,dl,dh⟩:=f
 have wc:0<=m:= L
 have wd:m % 2= 0:= by clear*-K t;omega
 subst r
 rcases(show m=0\/m=2\/m=4\/m=6\/m=8\/m=10\/m=12\/m=14 by clear*-wc ms wd;omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rcases(show (i=0/\e=0)\/(i=0/\e=1)\/(i=1/\e=1) by clear*-x;omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   (have hk:k= _:= eq_sub_of_add_eq K;subst hk;grind (liaSteps:=3500) (splits:=30) -ring))
end
section
lemma gbu (p:Rows) (W:0<=g) (gg:g=G) (yy:y=j)
  (O:0<=b/\b<=i) (S:e=1->y=(if 0<g then 1 else 0))
  (wf:l<=2*Z-o) (wj:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wa:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wh:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wi:b=1->a=1->k= -2->0<=R)
  (K:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (f:k%2=0) (pay:R+T-(R+T)%2<=v):
  0<=12*k-l-6*Z+4*a-o-a%2+40*i-3*b+4*v:=by
 subst G j
 have L:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have P:=p.second_factor
 have M:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have E:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have C:0<=y/\y<=1:=by have:=p.source;omega
 have z:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have V:a+h=4*d+3*y:=by clear*-hf P;omega
 have u:a<=4*d+3*y+i:=by clear*-V hh;omega
 have dd: -i<=d:=by clear*-u L z C;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-L;omega
 have wb:a%2<=d+y+i:=by clear*-u L z C;omega
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu M;omega
 have h4:0< Z->4*Z≤π₀+1-y:=by
  intro F
  have:=(pc F).2
  clear*-this ft hz C;omega
 have A:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear*-hp L z C q;omega
 have sq:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-M hh hp;omega
 have k2:=f
 have c:4*R+4*T-4<=4*v:=by clear*-pay;omega
 have bt:a=0->b<=k+2*i-m:=by clear*-kk lI z O;omega
 by_contra! U
 have x:12*k-8*Z+4*a-a%2+40*i-3*b+4*v<0:=by clear*-U wf;omega
 rcases sq with I|r
 ·have J:k+2*i=m/\(m=0\/m=2):=by
   clear*-x kk A ft ro c I u z C O k2 M
   omega
  clear*-x J A ft ro c I u z C O L pay f bt tp wa V pc hz
  obtain⟨wg,w|w⟩:=J<;>subst m<;>rcases(show i=0\/i=1 by clear*-z;omega) with rfl|rfl <;>
   grind (liaSteps:=3400) -ring
 have B: -m-i<=T:=by clear*-r ft z;omega
 have zz:Z<=m+i:=by clear*-r A z C;omega
 have nz:0< Z:=by
  clear*-x kk rl c B z C dd L M O k2 ro r bt pay f tp
  grind (liaSteps:=2300) -ring
 have D:Z≤ -R\/Z≤ -g-T:=by
  have:=(pc nz).1
  clear*-this hz;omega
 have n:3*m<=4*d+2*y+4*g ∨
   m+y+i-a<=4*g\/m+(m+1)/2+e<=6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear*-this K E hq P
   by_cases F:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear*-up E P;omega
 have ru:4*R>=4*d+2*y+4*g-2*m-2*i-2*a\/4*R>=m-2*i-2*a:=by
  clear*-po pl P E
  by_cases up:θ-m<(m+1)/2<;>omega
 have N:k+2*i=m:=by
  clear*-x kk rl c B zz D n ru z C dd L M O k2 W u
  grind (liaSteps:=3500) -ring
 have s:0<=a/\a<=5:=by
  clear*-x N rl c B zz D n ru z C dd L M O W u f
  grind (liaSteps:=4400) -ring
 have gr:4*R>=4*d+4*y-4*g-4*a\/4*R>=2*y-8*g+m-2*a-2:=by
  clear*-bo E P hq
  by_cases h:0<θ-(m+1)/2-a<;>omega
 have t:m+i-1<=Z/\m<=10/\k%2=0:=by
  clear*-x N s rl c B zz D n ru z C dd L M O W u f gr
  grind (liaSteps:=3400) -ring
 have gf:0<=g/\(g<=1\/Z≤ -R):=by
  clear*-t D W B;omega
 clear*-x N s c B zz D n ru z C u M O W f pay bt P E hq pl A r t gf gr pc hz tp ro K bo
 obtain⟨nm,am⟩:=s
 have wd:0<=m:= M
 have wc:m<=10:= t.2.1
 have we:m % 2= 0:= by clear*-N t;omega
 rcases(show m=0\/m=2\/m=4\/m=6\/m=8\/m=10 by clear*-wd wc we;omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rcases(show i=0\/i=1 by clear*-z;omega) with rfl|rfl <;> grind (liaSteps:=3500) (splits:=20) -ring)
