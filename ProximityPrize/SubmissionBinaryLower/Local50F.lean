import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma l5A (hm:0<=m) (hi:0<=i/\i<=e/\e<=1) (ha:0<=a)
  (hy:0<=y/\y<=1) (kO:a<=4*d+3*y+i) (bs:0<=b/\b<=i) (hz:0<=zd)
  (hn:0<=H) (hc:H+i<=1) (even:(k+2*a)%4=0)
  (kd:2*((m+1)/2)-2*i<=k)
  (f:m=0 → -a-3*i-1+e<=4*R) (t: -m-2*i-2*a<=4*R)
  (one:b=1->a=1->k= -2->0<=R) (lI:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (br:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0)
  (PI:(k+4*H-2*a-4*R)%8=0) (ag3:(o+2*g-l-2*a-4*R)%8=0)
  (go:(g-zd)%4=0) (ho:o=2*d+y) (L:l=2*Z-o)
  (h:Z≤ -(zd+R)) (pos:0< Z)
  (rate:4*Z<=2*m+a+3*i+1-y\/Z<=m+i):False:=by
 let D:=k+2*i-m
 let w:= -R-Z-zd
 have N:0<=w:=by unfold w;clear*-h;omega
 have K:0<=D:=by unfold D;clear*-kd;omega
 have hb:b=1->(a=0\/0< m)->1<=D:=by unfold D;clear*-lI;omega
 have pd: -i<=d:=by clear*-kO hi hy ha;omega
 have C:a%2<=a:=by clear*-ha;omega
 have z:48*(D-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0 ∨
   12*(D-b)+i+a+3*d-2*y-2*(a%2)+5*w+6*zd+H<0:=by
  unfold D w
  clear*-rate br t
  rcases rate with x|x
  ·left;omega
  ·right;omega
 have no:(D-b<0/\b=1/\D=0/\i=1/\m=0/\k= -2/\H=0)\/b<=D:=by
  by_cases q:b<=D
  ·exact .inr q
  ·left
   have bt:b=1:=by clear*-q K bs hi;omega
   have mt:m=0:=by clear*-q K bs hi hm hb bt;omega
   unfold D at q K ⊢
   clear*-q K bs hi mt hc hn;omega
 rcases no with ⟨wa,J,G,B,S,M,O⟩|U
 ·have T: -a-3<=4*R:=by have v:=f S;clear*-v B hi;omega
  have E:3<=a:=by
   clear*-ha B S M even one J pos hz h;omega
  have s:3+a+6*d-4*y-4*(a%2)+30*w+32*zd<24:=by
   unfold w;clear*-T br S M B J O;omega
  have j:a<=13/\zd=0/\R= -Z:=by
   unfold w at s N
   clear*-s E hz N hy kO B;omega
  obtain⟨le,W,V⟩:=j
  have p:a=9/\Z=3:=by
   clear*-br T M O V W J B E le kO hy pos PI even
   grind (liaSteps:=700) -ring
  clear*-p L ho ag3 go W V br M B J O kO hy
  omega
 ·rcases z with Q|Q
  ·have n:D=b/\m<=1/\a<=12/\zd<=5:=by
    clear*-Q U hm hi ha hy kO hn hz
    grind (liaSteps:=700) -ring
   unfold D at n
   have cases:(m=0/\i=0/\b=0/\k=0)\/(m=0/\i=1/\b=0/\k= -2) ∨
     (m=1/\i=1/\b=1/\k=0):=by
    clear*-n even kd hm hi bs
    grind (liaSteps:=500) -ring
   clear*-cases n hm hi ha hy kO bs hn hc even kd f t br h pos rate hz L ag3 go ho
   rcases cases with c|c|c
   ·clear*-c n hi ha hy kO hn even f t br h pos rate hz
    grind (liaSteps:=1000) -ring
   ·have p:a=1/\y=1/\Z=1/\R= -1/\zd=0:=by
     clear*-c n hi ha hy kO hn even f t br h pos rate hz
     grind (liaSteps:=1000) -ring
    clear*-p L ag3 go ho;omega
   ·clear*-c n hi ha hy kO hn even t br h pos rate hz
    grind (liaSteps:=1000) -ring
  ·have G:b=D/\w=0/\zd=0/\a<=5:=by
    clear*-Q hm U N hz ha kO pd hi hy hn C
    grind (liaSteps:=500) -ring
   have I:Z= -R/\zd=0/\k=b-2*i+m:=by
    unfold D w at G;clear*-G;omega
   have r:m<=3:=by
    clear*-I br t h ha kO hy hn C hi hz G;omega
   have A:2*o+2*Z-2*a=8*((o+Z-a)/4):=by
    clear*-I ag3 ho L go;omega
   obtain⟨_,_,_,j⟩:=G
   clear*-r j I hm hi ha hy kO bs hn hc even kd f t br PI ho pos A
   by_cases mm:m=0
   ·by_cases P:i=0<;>grind (liaSteps:=900) -ring
   by_cases P:i=0
   ·grind (liaSteps:=900) -ring
   clear*-r j I hm hi ha hy kO bs hn even kd t br pos mm P
   have mi:m=1:=by grind (liaSteps:=800) -ring
   have F:a=0\/a=2\/a=4:=by clear*-j I mi P hi bs kd even ha;omega
   rcases F with u|u|u<;>grind (liaSteps:=800) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s D u:ℤ}
lemma lW8 (ha:0<=a) (kO:a<=4*d+3*y+i) (hi:0<=i/\i<=e/\e<=1)
  (hy:0<=y/\y<=1) (bs:0<=b/\b<=i) (lI:b=1->0< D)
  (jS:r<=a-y-i\/3*r<=4*d+2-2*e)
  (j:0<=s/\s<=3) (du:0<=D/\0<=u) (even:(r+D-2*i+2*a)%4=0)
  (flat:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (l:a+e-i< r+4*s->(a+e-i-r)%2=0)
  (node:e=1->y=0->s=0/\0< r)
  (hH:0<=H/\H+i<=1) (PI:(3*r+D+4*H-4*d-2*y)%8=0)
  (Di:24*D-9*r+30*u+7*a+12*d-y-4*(a%2)-3*i-24*b+2*s+2*H<0):
  False:=by
 have f: -i<=d:=by clear*-ha kO hy hi;omega
 have o:s=0\/s=1\/s=2\/s=3:=by clear*-j;omega
 have c:a%2<=a:=by clear*-ha;omega
 have m:b<=D:=by clear*-hi du bs lI;omega
 rcases jS with h|h
 ·have g:d<=1/\a<=8/\u=0/\D=b ∧ -2<=r/\r<=8:=by
   clear*-ha kO hi hy bs du h Di f c j hH m;omega
  clear*-g h Di hi hy bs kO ha j hH even flat l node PI o f
  by_cases q:i=0<;>by_cases t:y=0 <;>
   first | grind (liaSteps:=1400) -ring | interval_cases d<;>grind (liaSteps:=1900) -ring
 ·have g:a<=1/\D=b/\u=0 ∧ -2<=4*d-3*r/\4*d-3*r<=2:=by
   clear*-ha hi hy bs du h Di c j m hH;omega
  have p:(a+e-i-r)%2=0\/r+4*s<=a+e-i:=by
   by_cases n:a+e-i< r+4*s
   ·exact Or.inl (l n)
   ·exact Or.inr (le_of_not_gt n)
  clear l
  by_cases q:i=0<;>by_cases t:y=0 <;>
   first | grind (liaSteps:=1800) -ring | rcases o with k|k|k|k<;>grind (liaSteps:=2400) -ring
end
section
lemma eC0 (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (bmX:e=1->y=(if 0<g then 1 else 0))
  (wg:l<=2*Z-o) (wd:l%2=y) (z0:0<=Z)
  (lI:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (a4M:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wn:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (one:b=1->a=1->k= -2->0<=R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (PI:(k+4*H-2*a-4*R)%8=0) (ag3:(o+2*g-l-2*a-4*R)%8=0)
  (OY:0< Z->l=2*Z-o):
  0<=12*k-l-13*Z+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H:=by
 subst G j
 have P:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have C:=p.leading
 have hh:=p.middle
 have A:0<=y/\y<=1:=by have:=p.source;omega
 have q:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have I:=p.second_factor
 have hf:=p.factor
 have E:=p.wronskian
 have wa (f:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have we:=p.polar f
  refine⟨we, ?_⟩
  have hq:=p.second_wronskian
  clear*-hq sharp we E I
  by_cases v:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear*-v;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear*-v;omega
   rw[c] at sharp
   omega
 have wl:a+h=4*d+3*y:=by clear*-hf I;omega
 have n:a<=4*d+3*y+i:=by clear*-wl hh;omega
 have dd: -2*i<=2*d:=by clear*-n C q A;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu P;omega
 have N:0<=k+2*i-m:=by clear*-kk;omega
 have M:=p.denominator
 have wi:a%2<=a:=by clear*-C;omega
 have wj: -i<=o:=by clear*-n A I q C;omega
 by_contra! W
 have O:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0:=by
  clear*-W wg I;omega
 have gv:g%4<=zd:=by clear*-go M;omega
 have yi:e=1->(y=0/\g=0)\/(y=1/\0< g):=by
  intro he
  have:=bmX he
  clear*-this g0
  split at this<;>omega
 have v:0< Z:=by
  by_contra! h
  have wb:m=0/\k=0/\i=0/\a=0/\y=1/\d=0/\R=0/\Z=0/\zd<=1:=by
   clear*-O P kk C dd q bs wi even lI n A rl M hn one kd h
   grind (liaSteps:=1200) -ring
  clear*-wb wg W I go ag3 bs M hn
  omega
 have hp:=p.quartic
 have ft:=p.GW
 obtain⟨h1,h2⟩:=p.second_companion v
 have h4:4*Z<=π₀+1-y:=by clear*-h2 ft M A;omega
 have cc:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=by clear*-hp P hh;omega
 have K (mm:m=0): -a-3*i-1+e<=4*R:=by
  clear*-ro hp mm q hh C;omega
 have t:=p.parity37
 have eq:=OY v
 have right:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   have wf:4*Z<=2*m+a+3*i+1-y\/Z<=m+i:=by clear*-cc h4 q A;omega
   exact l5A P q C A n bs M hn hc even kd K rl one lI O PI ag3 go I eq h v wf
  ·clear*-h;omega
 have L:m=0 → -i<=T->False:=by
  intro x V
  have wm:i=1/\e=1/\Z=1/\g=0/\y=0/\T= -1:=by
   clear*-right x V q g0 yi v;by_cases eq:i=1<;>omega
  clear*-wm O N bs C n one even flat lI rl hn M x
  grind (liaSteps:=1100) -ring
 rcases cc with aa|mm
 ·have c4:4*Z<=2*m+a+3*i+1-y:=by clear*-h4 aa;omega
  have F:4*m+4*i-e<=2*m+a+3*i:=by clear*-aa hp;omega
  have J:m=0/\k= -2/\i=1:=by
   have wh:48*(k+2*i-m-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0:=by
    clear*-O c4 rl;omega
   have x:m=0:=by
    by_contra mn
    have db:b<=k+2*i-m:=by clear*-lI mn P q bs N;grind -ring
    clear*-wh db mn P q bs n F kd A M hn C
    grind (liaSteps:=700) -ring
   have wc:=K x
   have w:48*k+2*a+12*d+7*y-18+3*e+102*i-48*b-8*(a%2)<0:=by
    clear*-wc c4 O x M hn;omega
   have kc:k<=0:=by clear*-w q bs n A C;omega
   have U:k=0\/k= -2/\i=1:=by clear*-kc q even kd x;omega
   rcases U with U|U
   ·have ae:a%2=0:=by clear*-U even;omega
    have i0:i=0:=by clear*-U ae w q bs n A C;omega
    have ad:4<=a/\1<=d:=by clear*-i0 x ae v c4 n A;omega
    clear*-i0 ad w U ae q bs A;omega
   ·exact⟨x,U⟩
  exact L J.1 (by clear*-tp J;omega)
 ·have wo:Z<=m+i:=by clear*-h4 mm q A;omega
  have V: -m-i<=T:=by clear*-mm ft q;omega
  have hg:Z+g<=m+i:=by clear*-right V;omega
  by_cases f:θ-m<(m+1)/2
  ·obtain⟨pp,wk⟩:=wa f
   have x:0< m:=by clear*-hu f;omega
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1->0< D:=by
    intro h
    have h1:=lI h (.inr x)
    unfold D;clear*-h1;omega
   have cu:r<=a-y-i\/3*r<=4*d+2-2*e:=by unfold r;clear*-wk;omega
   have se:0<=s/\s<=3:=by unfold s;clear*-g;omega
   have du:0<=D/\0<=u:=by unfold D u;clear*-N V;omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D;clear*-even;omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u;clear*-pp flat I E;omega
   have pm:a+e-i< r+4*s->(a+e-i-r)%2=0:=by
    have sg:4*s<=4*g:=by unfold s;clear*-g0;omega
    intro lt
    have h:=t x (by unfold r at lt;clear*-sg lt;omega)
    unfold r;clear*-h;omega
   have nd:e=1->y=0->s=0/\0< r:=by
    intro ee yy
    have z:g=0:=by have:=bmX ee;clear*-this yy g0;split at this<;>omega
    unfold r s;clear*-z x;omega
   have an:(3*r+D+4*H-4*d-2*y)%8=0:=by
    unfold r D;clear*-pp PI E I;omega
   apply lW8 C n q A bs bt cu se du ev fl pm nd ⟨hn,hc⟩ an
   unfold r s D u;clear*-O gv right pp I E;omega
  ·have r0:(m+1)/2-i<=a+2*R:=by clear*-pl f;omega
   have x:0< m:=by
    by_contra! z
    exact L (by clear*-z P;omega) (by clear*-z V;omega)
   have np:b<=k+2*i-m:=by clear*-lI q bs x N;by_cases bb:b=1<;>omega
   have nn:24*g+7*a-7*y-4*(a%2)-3*i-24*b+2*zd+24*(k+2*i-m)+2*H<0:=by
    clear*-hg E I f r0 O;omega
   have J:g=0/\a<=1/\k+2*i-m=b/\Z=m+i/\T= -m-i:=by
    clear*-nn hg right V P q C A I E f r0 O g0 v np hn M
    omega
   have wd:(y+m+i-a)%2=0:=by
    clear*-J I flat ag3 eq;omega
   have B:y=1/\a=1/\e=0/\i=0/\b=0/\m%2=0:=by
    have pm:=t x
    clear*-nn J q A C bs even wd yi M hn x pm
    grind (liaSteps:=700) -ring
   have S:=t x (by clear*-B x;omega)
   clear*-B S;omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
private lemma i9B (kO:a<=4*d+3*y+i) (hi:0<=i/\i<=e/\e<=1)
  (hy:0<=y/\y<=1) (hm:0<=m) (hn:0<=H)
  (l:m-2*i<=k) (even:(k+2*a)%4=0)
  (light:4*Z<=2*m+a+3*i+1-y)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have c:3*m+9*(k+2*i-m)<3*(a%2)+3-3*i:=by omega
 have b:m=0/\k= -2*i:=by clear*-c l hi hm even;omega
 have h:(a+3*i)%2=0:=by clear*-even b;omega
 have g:4*Z<=a+3*i:=by clear*-light h b hy;omega
 have f:a%2=i:=by clear*-h hi;omega
 have n:(a+3*i)%4=0:=by
  clear*-ba hi kO hy g b f hn
  by_contra o
  have:=show 4*Z+1<=a+3*i by omega
  omega
 have j:a<=4*d+i:=by clear*-kO hy n;omega
 clear*-ba g f j hn b;omega
private lemma l2X (ha:0<=a) (kO:a<=4*d+3*y+i) (hi:0<=i/\i<=e/\e<=1)
  (hy:0<=y/\y<=1) (hm:0<=m) (hn:0<=H)
  (g:m-2*i<=k) (even:(k+2*a)%4=0)
  (z:Z<=m+i) (c:Z≤ -R) (b: -m-2*i-2*a<=4*R)
  (PI:(k+4*H-2*a-4*R)%8=0)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have f:4*d-3*(a%2)+3*i+9*(k+2*i-m)+3*H<0:=by clear*-z c b ba;omega
 have l:0<=d:=by
  by_contra! h
  have:a=0/\i=1:=by clear*-ha kO hy hi h;omega
  clear*-this kO hm g hn hy ba c b;omega
 have j:d=0/\a%2=1/\i=0/\H=0/\k=m:=by clear*-f g hi hn l;omega
 have n:m=2/\a=3:=by clear*-j g even ba kO hy hm ha c b;omega
 clear*-j n PI ba c b;omega
private lemma meH (ha:0<=a) (kO:a<=4*d+3*y+i) (hi:0<=i/\i<=e/\e<=1)
  (hy:0<=y/\y<=1) (hm:0<=m) (hn:0<=H)
  (j:m-2*i<=k) (even:(k+2*a)%4=0)
  (o:0< m->a+e-i< m->(a+e-i-m)%2=0)
  (PI:(k+4*H-2*a-4*R)%8=0)
  (hg:Z+g<=m+i)
  (jS:((m-4*g<=a-y-i)/\2*R=2*d+y+2*g-m-i-a)\/3*(m-4*g)<=4*d+2-2*e)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have h:9*(k+2*i-m)-3*(m-4*g)+2*a+4*d-3*(a%2)+i+3*H<0:=by clear*-ba hg;omega
 rcases jS with ⟨c,l⟩|c
 ·have b:i=0/\a%2=1/\H=0/\k=m/\m-4*g=a-y:=
   by clear*-c h j hi kO hn;omega
  have f:y=1/\a=4*d+3:=by clear*-c h b even kO hy;omega
  clear*-PI b f l;omega
 ·have b:i=0/\H=0/\k=m/\a=1/\e=0/\3*(m-4*g)=4*d+2:=by
   clear*-c h j hi ha hn even
   have n:k=m-2*i/\H=0/\a<=1:=by omega
   by_cases z:a=0<;>by_cases q:i=0<;>omega
  have p:2<=m:=by clear*-hm b even;omega
  have:=o (by omega) (by omega)
  clear*-this b even;omega
lemma cxT (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (bmX:e=1->y=(if 0<g then 1 else 0))
  (L:l<=2*Z-o) (wb:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (a4M:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wa:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (one:b=1->a=1->k= -2->0<=R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (PI:(k+4*H-2*a-4*R)%8=0) (ag3:(o+2*g-l-2*a-4*R)%8=0)
  (OY:0< Z->l=2*Z-o):
  0<=9*k-l-10*Z+2*a+4*d-o-3*(a%2)+31*i+3*H:=by
 subst G j
 have v:=p.leading
 have O:=p.middle
 have hf:=p.factor
 have J:=p.second_factor
 have x:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have A:=p.wronskian
 have hq:=p.second_wronskian
 have z:=p.denominator
 have P:=p.quartic
 have N:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have S:=p.second_companion
 have pe:=p.parity37
 have u:0<=y/\y<=1:=by have:=p.source;clear*-this;omega
 have t:0<=i/\i<=e/\e<=1:=by have:=p.site;clear*-this;omega
 have I:a+h=4*d+3*y:=by clear*-hf J;omega
 have f:a<=4*d+3*y+i:=by clear*-I O;omega
 have U: -i<=d:=by clear*-f v t u;omega
 have C:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-v;omega
 have E:a%2<=d+y+i:=by clear*-f v t u;omega
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu x;omega
 have F:0< Z->4*Z<=π₀+1-y:=by
  intro r
  have:=(S r).2
  clear*-this N z u;omega
 have s:4*Z<=π₀+1-y:=by
  by_cases z:0< Z
  ·exact F z
  ·clear*-z P u v t;omega
 by_contra! D
 have B:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0:=by
  clear*-D L;omega
 have sq:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=by clear*-x O P;omega
 rcases sq with w|n
 ·exact i9B f t u x hn C even (by clear*-s w;omega) B
 have tt: -m-i<=T:=by clear*-N n t;omega
 have K:Z<=m+i:=by clear*-s n t u;omega
 have r:0< Z:=by
  clear*-B C v x t hn f u U even
  by_cases ii:i=0<;>by_cases aa:a=1<;>omega
 have hg:Z+g<=m+i:=by
  rcases le_max_iff.mp (S r).1 with h|h
  ·exact(l2X v f t u x hn C even K (by clear*-h z;omega) rl PI B).elim
  ·clear*-h tt;omega
 apply meH v f t u x hn C even pe PI hg _ B
 by_cases q:θ-m<(m+1)/2
 ·have W:=po q
  clear*-sharp hq A J W
  by_cases r:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear*-r;omega
   omega
  ·left;omega
 ·right
  have V:e=1->y=1->0< g:=by
   intro M yy
   have:=bmX M
   clear*-this yy;split at this<;>omega
  clear*-V t u J A g0 q
  by_cases M:e=1<;>by_cases yy:y=1<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma cVP (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (bmX:e=1->y=(if 0<g then 1 else 0))
  (V:l<=2*Z-o) (wj:l%2=y) (z0:0<=Z)
  (lI:b=1->(a=0\/0< m)->m+1<=k+2*i)
  (a4M:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wg:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (one:b=1->a=1->k= -2->0<=R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (PI:(k+4*H-2*a-4*R)%8=0) (ag3:(o+2*g-l-2*a-4*R)%8=0)
  (OY:0< Z->l=2*Z-o):
  0<=17*k-l-20*Z+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H:=by
 have wh:=eC0 p g0 gg yy bs bmX V wj z0 lI a4M hn hc ex wg site tp ro one sharp even flat go PI ag3 OY
 have S:=cxT p g0 gg yy bs bmX V wj z0 (fun u v=> lI u (.inl v)) a4M hn hc ex wg site tp ro one sharp even flat go PI ag3 OY
 subst G j
 have O:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have P:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have wb:=p.wronskian
 have hq:=p.second_wronskian
 have E:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have B:0<=y/\y<=1:=by have:=p.source;clear*-this;omega
 have A:0<=i/\i<=e/\e<=1:=by have:=p.site;clear*-this;omega
 have wl:a+h=4*d+3*y:=by clear*-hf P;omega
 have C:a<=4*d+3*y+i:=by clear*-wl hh;omega
 have dd: -i<=d:=by clear*-C O A B;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-O;omega
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu hm;omega
 have h4:0< Z->4*Z<=π₀+1-y:=by
  intro s
  have:=(pc s).2
  clear*-this ft E B;omega
 have L:4*Z<=π₀+1-y:=by
  by_cases E:0< Z
  ·exact h4 E
  ·clear*-E hp B O A;omega
 by_contra! wd
 have z:17*k-22*Z+5*a+6*d-2*y-3*(a%2)+56*i-8*b+zd+2*R+4*H<0:=by
  clear*-wd V P;omega
 have s:0< Z:=by
  by_contra! z1
  have wm:k=m/\m=0/\i=0/\d=0/\a=0/\R=0/\zd<=1/\y=1:=by
   clear*-z1 z0 z rl kk bs B A E hn O az C hm even;omega
  clear*-z1 z0 wm go ag3 P wd V bs E hn
  omega
 have lz:=OY s
 have wo:8*k-10*Z+3*a+2*d-2*y+25*i-8*b+zd+2*R+H<0:=by
  clear*-wd S P;omega
 have od:a%2<=1:=by omega
 have wa:m+b<=k+2*i\/m=0:=by clear*-hm A bs lI kk;omega
 have sq:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=by clear*-hm hh hp;omega
 by_cases t:π₀<=2*m+a+3*i
 ·have U:m=0/\k= -2*i:=by
   have M:34*(k-m+2*i)+10*m+4*d+6*i-16*b+y+e<18:=by
    clear*-z ro L t C E hn od;omega
   clear*-M kk wa hm bs A B dd even;omega
  have ev:a%2=i/\(a+3*i)%2=0:=by clear*-even U A;omega
  have f:4*Z=a+3*i:=by
   have ce:4*Z<=a+3*i:=by clear*-t L U B ev;omega
   by_contra ne
   have a4M:4*Z+2<=a+3*i:=by clear*-ne ce ev;omega
   have dn:d>=0:=by clear*-s a4M C A B;omega
   clear*-a4M dn z ro t U ev E hn bs A B C;omega
  have W: -Z<=R ∧ -Z<=T:=by clear*-f t U ro ft A;omega
  have N:Z<=d+i:=by clear*-f C B;omega
  have il:i=1/\H=0:=by
   clear*-f s N U ev W z E hn A bs B hc;omega
  have cp:g%4=0/\(R+Z)%4=0:=by
   have:=(pc s).1
   clear*-this flat go W g0 E;omega
  have I:Z%2=1/\y=0/\(2*d+Z+3)%4=0:=by
   clear*-f il U cp ag3 PI B P lz;omega
  have b1:b=1:=by clear*-I z il U ev f N W cp E s bs;omega
  have rr:R= -Z/\d<=3:=by
   clear*-I z il U ev f N W cp E s b1;omega
  have dn:0<=d:=by clear*-N il s;omega
  clear*-rr I il U ev f N s z E wh P lz b1 dn
  have du:=rr.2
  interval_cases d<;>omega
 have K:=sq.resolve_left t
 have tt: -m-i<=T:=by clear*-K ft A;omega
 have zz:Z<=m+i:=by clear*-K L A B;omega
 have pm:0< m:=by clear*-t K hm A O;omega
 have sk:=wa.resolve_right (ne_of_gt pm)
 have hg:Z+g<=m+i:=by
  rcases le_max_iff.mp (pc s).1 with r|r
  ·have br:m+28*(m+i-Z)+6*i+18*b+34*(k-m+2*i-b)+5*(4*R+m+2*i+2*a)+
      12*d+18*zd+8*H<10:=by
    clear*-z r od B;omega
   have n:0<=d:=by
    by_contra! h
    have a0:a=0:=by clear*-C O h A B;omega
    clear*-a0 br zz sk dd E hn rl A bs pm r s h
    omega
   have we:d=0/\Z=m+i/\H=0/\k=m-2*i/\zd=0/\4*R+m+2*i+2*a<=1/\a<=3+i:=by
    clear*-br zz sk E hn rl A bs pm n C B even
    omega
   have eq:m=2/\R= -m-i/\a=3+i:=by
    clear*-we r pm rl even A;omega
   clear*-eq we PI;omega
  ·clear*-r tt;omega
 let w:=4*R+m+2*i+2*a
 have wn:0<=w:=by unfold w;clear*-rl;omega
 have pr:(2*m<=w/\3*m<=4*d+2*y+4*g)\/4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have eq:=po q
   right;clear*-eq wb P;omega
  ·left;clear*-q pl P wb;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i<=0\/2*y-8*g-w+2*m+2*e-2<=0:=by
  unfold w
  clear*-sharp hq wb P
  by_cases s:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear*-s;omega
   omega
  ·left;omega
 have wi:0<=12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H:=by
  clear*-lz wh P;omega
 have wk:0<=9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H:=by
  clear*-lz S;omega
 have wf:4+4*d+4*g+2*(a%2)<=m+2*a+w:=by
  unfold w
  clear*-wk wi z hg sk hn bs
  omega
 have M:34*(k-m+2*i-b)+44*(m+i-g-Z)+18*b+44*g+8*a+12*d+w <
    11*m+2*i+4*y+6*(a%2):=by
  unfold w
  clear*-z E hn
  omega
 rcases pr with D|J
 ·have eq:k=m-2*i/\g=0/\Z=m+i/\a<=1:=by
   clear*-M D sk hg O az bs A B g0
   by_cases aa:2<=a<;>omega
  have y1:y=1:=by
   clear*-eq M wf D sk A B O bs
   omega
  have e0:e=0/\i=0:=by
   by_contra x
   have:=bmX (by clear*-x A;omega)
   clear*-this y1 eq;split at this<;>omega
  have am:a=1/\m>=2/\m%2=0:=by
   clear*-eq e0 ag3 even P lz y1 pm O;omega
  have:=pe pm (by clear*-e0 am;omega)
  clear*-this am e0;omega
 rcases sx with D|wc
 ·have mg:m-4*g<=a-y-i:=by clear*-D J;omega
  have lo:y=1/\a=4*d+3+i/\k=m-2*i+b/\Z=m+i-g/\m-4*g=a-y-i/\H=0:=by
   unfold w at J
   clear*-wo J mg sk hg C E hn B
   omega
  have F:0<=3*i+9*b-3*(a%2)/\3*i+9*b-3*(a%2)<1:=by
   unfold w at J
   clear*-lo J wk z E
   omega
  clear*-lo F bs A;omega
 ·have ea:a<=1:=by
   clear*-M J wc hg sk O g0 bs A B od
   omega
  clear*-ea wf J B O;omega
