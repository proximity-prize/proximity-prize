import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma gbx (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (E:0<=b/\b<=i) (x:e=1->y=(if 0<g then 1 else 0))
  (wq:l<=2*Z-o) (wp:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (O:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wo:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wd:b=1->a=1->k= -2->0<=R)
  (A:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (q:(k+2*a)%4=0) (wb:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4<=v):
  0<=3*k-5*Z+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v:=by
 subst G j
 have J:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have B:=p.leading
 have hh:=p.middle
 have C:0<=y/\y<=1:=by have:=p.source;omega
 have w:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have ho:=p.second_factor
 have hf:=p.factor
 have V:=p.wronskian
 have wc (f:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have we:=p.polar f
  refine⟨we, ?_⟩
  have hq:=p.second_wronskian
  clear*-hq A we V ho
  by_cases L:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear*-L;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear*-L;omega
   rw[c] at A
   omega
 have I:a+h=4*d+3*y:=by clear*-hf ho;omega
 have n:a<=4*d+3*y+i:=by clear*-I hh;omega
 have S: -2*i<=2*d:=by clear*-n B w C;omega
 have K:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu J;omega
 have wk:0<=k+2*i-m:=by clear*-K;omega
 have hz:=p.denominator
 have t:a%2<=a:=by clear*-B;omega
 have wg: -i<=o:=by clear*-n C ho w B;omega
 have F:0<=7*zd+3*v:=by
  clear*-g0 hz go pay
  by_cases wm:g+zd<=1<;>omega
 have gv:3*g-6<=7*zd+3*v:=by clear*-go pay hz;omega
 have wn:e=1->(y=0/\g=0)\/(y=1/\0< g):=by
  intro he
  have:=x he
  clear*-this g0
  split at this<;>omega
 by_contra! M
 have L:0< Z:=by clear*-M J K B S w E t F;omega
 have hp:=p.quartic
 have ft:=p.GW
 obtain⟨h1,h2⟩:=p.second_companion L
 have h4:4*Z≤π₀+1-y:=by clear*-h2 ft hz C;omega
 have cc:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-hp J hh;omega
 rcases cc with P|mm
 ·have c4:4*Z<=2*m+a+3*i+1-y:=by clear*-h4 P;omega
  have N:2*m+3*a+16*d+13*i-8*b+5*y<5+8*(a%2):=by
   clear*-M F K c4;omega
  clear*-N M c4 J kd B n C w E t q lI F O I S hh K z0
  have z:i=1->y=0->a>0->False:=by
   intro W yy P
   have nd:0<=d:=by clear*-W yy P n;omega
   have am:a=1/\m<=2:=by
    clear*-nd W yy P N E J
    have:a%2<=1:=by omega
    omega
   have kb:k= -2\/2<=k:=by clear*-q am K J W;omega
   clear*-M c4 W yy am kb nd F E K
   omega
  clear*-z M c4 J kd B n C w E t q lI F O I S hh K z0
  by_cases W:i=0<;>by_cases yy:y=0<;>by_cases P:a=0<;>first | exact z (by omega) (by omega) (by omega) | omega | grind (liaSteps:=1500) -ring
 have wj:Z<=m+i:=by clear*-h4 mm w C;omega
 have tl: -m-i<=T:=by clear*-mm ft w;omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   clear*-M h hz rl wj J kd B n C w E t q lI F S hh K z0 I
   by_cases W:i=0<;>by_cases yy:y=0<;>by_cases P:a=0<;>first | omega | (by_cases wd:a=1<;>by_cases mm:m=0<;>omega) | grind (liaSteps:=2000) -ring
  ·clear*-h;omega
 have hg:Z+g<=m+i:=by clear*-gr tl;omega
 by_cases f:θ-m<(m+1)/2
 ·obtain⟨pp,wh⟩:=wc f
  have m0:0< m:=by clear*-hu f;omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1->a=0->0< D:=by
   intro h a0
   have h1:=lI h a0
   unfold D;clear*-h1;omega
  have cu:r<=a-y-i\/3*r<=4*d+2-2*e:=by unfold r;clear*-wh;omega
  have du:0<=D/\0<=u:=by unfold D u;clear*-wk tl;omega
  have ev:(r+D-2*i+2*a)%4=0:=by unfold r D;clear*-q;omega
  have fl:(6*(g%4)+r+2*d+y+i-a-2*u)%8=0:=by
   unfold r u;clear*-pp wb ho V;omega
  have pm:a+e-i< r+4*(g%4)->(a+e-i-r)%2=0:=by
   have sg:4*(g%4)<=4*g:=by clear*-g0;omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt;clear*-sg lt;omega)
   unfold r;clear*-h;omega
  have nn:3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*zd+3*v-3*g<0:=by
   unfold r D u;clear*-M gr;omega
  have wa:d<=4/\a<=7/\u<=1/\D<=1 ∧ -4<=r/\r<=6:=by
   clear*-B n w C E du cu nn S t gv bt
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases P:a=0<;>first | omega | (by_cases wd:a=1<;>by_cases mm:m=0<;>omega) | grind (liaSteps:=2000) -ring
  let s:=g%4
  have sb:0<=s/\s<=3:=by unfold s;clear*-g;omega
  have wf:7*(s%2)-3*s<=7*zd+3*v-3*g:=by
   unfold s;clear*-pay hz go;omega
  have U:3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*(s%2)-3*s<0:=by
   clear*-nn wf;omega
  have wi:(6*s+r+2*d+y+i-a-2*u)%8=0:=fl
  have wl:a+e-i< r+4*s->(a+e-i-r)%2=0:=pm
  have d4:d<=4:=wa.1
  have d0: -1<=d:=by clear*-w S;omega
  clear*-d0 d4 U w B C cu n S sb ev wi wl bt E du wa
  clear_value s r D u
  obtain⟨s0,s3⟩:=sb
  by_cases W:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1200) -ring | interval_cases d<;>first | grind (liaSteps:=1000) -ring | interval_cases s<;>omega
 ·clear*-M hg J kd B n C w E t f F V ho g0 K
  grind (liaSteps:=1600) -ring
