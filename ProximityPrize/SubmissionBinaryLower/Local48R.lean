import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma gbw (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (K:0<=b/\b<=i) (w:e=1->y=(if 0<g then 1 else 0))
  (wn:l<=2*Z-o) (wm:l%2=y) (z0:0<=Z)
  (lI:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (F:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wk:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wl:b=1->a=1->k= -2->0<=R)
  (z:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (x:(k+2*a)%4=0) (O:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4<=v):
  0<=2*k-3*Z+a+2*d-a%2+8*i-b+2*zd+v:=by
 subst G j
 have L:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have B:=p.leading
 have hh:=p.middle
 have C:0<=y/\y<=1:=by have:=p.source;omega
 have q:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have S:=p.second_factor
 have hf:=p.factor
 have J:=p.wronskian
 have P (f:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have W:=p.polar f
  refine⟨W, ?_⟩
  have hq:=p.second_wronskian
  clear*-hq z W J S
  by_cases E:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear*-E;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear*-E;omega
   rw[c] at z
   omega
 have N:a+h=4*d+3*y:=by clear*-hf S;omega
 have n:a<=4*d+3*y+i:=by clear*-N hh;omega
 have dd: -2*i<=2*d:=by clear*-n B q C;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu L;omega
 have wg:0<=k+2*i-m:=by clear*-kk;omega
 have U:=p.denominator
 have t:a%2<=a:=by clear*-B;omega
 have wb: -i<=o:=by clear*-n C S q B;omega
 have sv:0<=2*zd+v:=by
  clear*-g0 U go pay
  by_cases wj:g+zd<=1<;>omega
 have gv:g-2<=2*zd+v:=by clear*-go pay U;omega
 have V:e=1->(y=0/\g=0)\/(y=1/\0< g):=by
  intro he
  have:=w he
  clear*-this g0
  split at this<;>omega
 by_contra! M
 have E:0< Z:=by clear*-M L kk B dd q K t sv;omega
 have hp:=p.quartic
 have ft:=p.GW
 obtain⟨h1,h2⟩:=p.second_companion E
 have h4:4*Z≤π₀+1-y:=by clear*-h2 ft U C;omega
 have cc:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-hp L hh;omega
 rcases cc with aa|mm
 ·have c4:4*Z<=2*m+a+3*i+1-y:=by clear*-h4 aa;omega
  clear*-M c4 L kd B n C q K t x lI sv F N
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>omega
 have wf:Z<=m+i:=by clear*-h4 mm q C;omega
 have tl: -m-i<=T:=by clear*-mm ft q;omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   clear*-M h U rl wf L kd B n C q K t x lI sv
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>omega
  ·clear*-h;omega
 have hg:Z+g<=m+i:=by clear*-gr tl;omega
 by_cases f:θ-m<(m+1)/2
 ·obtain⟨pp,wc⟩:=P f
  have m0:0< m:=by clear*-hu f;omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1->0< D:=by
   intro h
   have h1:=lI h (.inr m0)
   unfold D;clear*-h1;omega
  have cu:r<=a-y-i\/3*r<=4*d+2-2*e:=by unfold r;clear*-wc;omega
  have du:0<=D/\0<=u:=by unfold D u;clear*-wg tl;omega
  have ev:(r+D-2*i+2*a)%4=0:=by unfold r D;clear*-x;omega
  have fl:(6*(g%4)+r+2*d+y+i-a-2*u)%8=0:=by
   unfold r u;clear*-pp O S J;omega
  have pm:a+e-i< r+4*(g%4)->(a+e-i-r)%2=0:=by
   have sg:4*(g%4)<=4*g:=by clear*-g0;omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt;clear*-sg lt;omega)
   unfold r;clear*-h;omega
  have nn:2*D-r+3*u+a+2*d-a%2+i-b+2*zd+v-g<0:=by
   unfold r D u;clear*-M gr;omega
  have A:d<=4/\a<=20/\u=0/\D=0 ∧ -2<=r/\r<=21:=by
   clear*-B n q C K du cu nn dd t gv bt
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have nd:e=1->y=0->g=0/\0< r:=by
   intro ee yy
   have gz:g=0:=by have:=V ee;clear*-this yy;omega
   unfold r;clear*-gz m0;omega
  let s:=g%4
  have sb:0<=s/\s<=3:=by unfold s;clear*-g;omega
  have wa:2*(s%2)-s<=2*zd+v-g:=by
   unfold s;clear*-pay U go;omega
  have I: -r+a+2*d-a%2+i+2*(s%2)-s<0:=by
   clear*-nn wa A bt K q;omega
  have wh:e=1->y=0->s=0/\0< r:=by
   intro ee yy;unfold s;rw[(nd ee yy).1];exact⟨rfl,(nd ee yy).2⟩
  have wd:(r-2*i+2*a)%4=0:=by clear*-ev A;omega
  have we:(6*s+r+2*d+y+i-a)%8=0:=by unfold s;clear*-fl A;omega
  have wi:a+e-i< r+4*s->(a+e-i-r)%2=0:=pm
  have d4:d<=4:=A.1
  have d0: -1<=d:=by clear*-q dd;omega
  clear*-d0 d4 I wh q B C cu n dd sb wd we wi
  clear_value s r
  obtain⟨s0,s3⟩:=sb
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1200) -ring | interval_cases d<;>first | grind (liaSteps:=1000) -ring | interval_cases s<;>omega
 ·clear*-M hg L kd B n C q K t f sv J S g0
  omega
