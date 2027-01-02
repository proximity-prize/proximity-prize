import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma jb0 (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (K:0<=b/\b<=i) (S:e=1->y=(if 0<g then 1 else 0))
  (wg:l<=2*Z-o) (wl:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wi:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wj:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wk:b=1->a=1->k= -2->0<=R)
  (B:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (w:k%2=0) (V:(R+T)%2=0) (pay:g-zd-(g-zd)%2<=v):
  0<=7*k-4*l-2*Z+2*a+4*d-3*o+25*i-3*b+4*zd+2*v:=by
 subst G j
 have E:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have F:=p.second_factor
 have O:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have M:=p.wronskian
 have hq:=p.second_wronskian
 have J:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have z:0<=y/\y<=1:=by have:=p.source;omega
 have x:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have I:a+h=4*d+3*y:=by clear*-hf F;omega
 have q:a<=4*d+3*y+i:=by clear*-I hh;omega
 have dd: -i<=d:=by clear*-q E x z;omega
 have N:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-E;omega
 have wd:a%2<=d+y+i:=by clear*-q E x z;omega
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu O;omega
 have h4:0< Z->4*Z≤π₀+1-y:=by
  intro n
  have:=(pc n).2
  clear*-this ft J z;omega
 have C:4*Z≤π₀+1-y:=by
  by_cases J:0< Z
  ·exact h4 J
  ·clear*-J hp z E x;omega
 have wb:0<=2*d+y+i:=by clear*-q E z x;omega
 have W (f:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have wa:=p.polar f
  refine⟨wa, ?_⟩
  have hq:=p.second_wronskian
  clear*-hq B wa M F
  by_cases n:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear*-n;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear*-n;omega
   rw[c] at B
   omega
 have P:0<=4*zd+2*v:=by
  clear*-g0 J pay
  by_cases wh:g+zd<=1<;>omega
 have gv:2*g-2<=4*zd+2*v:=by clear*-pay J;omega
 by_contra! br
 have t:7*k-10*Z+2*a+6*d+y+25*i-3*b+4*zd+2*v<0:=by
  clear*-br wg F;omega
 have n:0< Z:=by clear*-t O N E dd x z K P;omega
 obtain⟨h1,h2⟩:=p.second_companion n
 have cc:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-hp O hh;omega
 rcases cc with aa|mm
 ·have c4:4*Z<=2*m+a+3*i+1-y:=by clear*-C aa;omega
  have A:m+2*d+y<=1:=by clear*-t P N c4 q x K;omega
  clear*-t c4 O kd E q z x K w lI P I dd hh N n A
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
   first | omega | grind (liaSteps:=1200) -ring
 have wf:Z<=m+i:=by clear*-C mm x z;omega
 have tl: -m-i<=T:=by clear*-mm ft x;omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   have U:2*a<=2*m+2*i+4*d+3*y-e:=by clear*-mm hp I;omega
   have A:3*m+3*e<7*y:=by clear*-t h J rl U N P K;omega
   clear*-t h J rl wf O kd E q z x K w lI P dd hh N n I A U
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
    first | omega | grind (liaSteps:=1200) -ring
  ·clear*-h;omega
 have hg:Z+g<=m+i:=by clear*-gr tl;omega
 by_cases f:θ-m<(m+1)/2
 ·obtain⟨pp,we⟩:=W f
  have m0:0< m:=by clear*-hu f;omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1->a=0->0< D:=by
   intro h a0
   have h1:=lI h a0
   unfold D;clear*-h1;omega
  have cu:r<=a-y-i\/3*r<=4*d+2-2*e:=by unfold r;clear*-we;omega
  have du:0<=D/\0<=u:=by unfold D u;clear*-N tl;omega
  let s:=g%2
  have ev:(r+D)%2=0:=by unfold r D;clear*-w;omega
  have fl:(2*s+r+2*d+y+i-a+2*u)%4=0:=by
   unfold s r u;clear*-pp V F M;omega
  have wc:2*g-2*s<=4*zd+2*v:=by
   unfold s;clear*-pay J;omega
  have L:7*D-3*r+10*u+2*a+6*d+y+i-3*b-2*s<0:=by
   unfold r D u;clear*-t gr wc;omega
  have sb:0<=s/\s<=1:=by unfold s;clear*-g;omega
  have pm:a+e-i< r+4*s->(a+e-i-r)%2=0:=by
   have sg:4*s<=4*g:=by unfold s;clear*-g0;omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt;clear*-sg lt;omega)
   unfold r;clear*-h;omega
  clear*-L x E z cu q dd sb ev fl pm bt K du
  clear_value s r D u
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases ss:s=0 <;>
   first | omega | grind (liaSteps:=1200) -ring
 ·clear*-t hg O kd E q z x K f P M F g0 N lI w n
  grind (liaSteps:=1600) -ring
