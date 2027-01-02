import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s D u:ℤ}
lemma lW7 (p:0<=a) (kO:a<=4*d+3*y+i) (f:0<=i/\i<=e/\e<=1)
  (t:0<=y/\y<=1) (w:0<=b/\b<=i) (lI:b=1->a=0->0< D)
  (jS:r<=a-y-i\/3*r<=4*d+2-2*e)
  (C:0<=s/\s<=3) (du:0<=D/\0<=u) (z:(r+D-2*i+2*a)%4=0)
  (A:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (v:a+e-i< r+4*s->(a+e-i-r)%2=0)
  (g:e=1->y=0->s=0/\0< r)
  (first:s=1->10*D-4*r+14*u+3*a+6*d-a%2-2*b < -2)
  (left:10*D-4*r+14*u+3*a+6*d-a%2-2*b<2*s)
  (right:10*D-4*r+14*u+3*a+6*d-a%2-2*b<2*(4-s)):
  False:=by
 have o:10*D-4*r+14*u+3*a+6*d-a%2-2*b<4:=by
  clear*-left right;omega
 have c: -i<=d:=by clear*-p kO t f;omega
 have m:a%2<=a:=by clear*-p;omega
 have J:y=0->(i=0\/(s=0/\0< r)):=by
  intro M
  by_cases h:e=1
  ·exact Or.inr (g h M)
  ·left;clear*-h f;omega
 have E:s=0\/s=1\/s=2\/s=3:=by clear*-C;omega
 clear g
 rcases jS with h|h
 ·have n:d<=2/\a<=12/\u=0/\D=0 ∧ -3<=r/\r<=12:=by
   clear*-p kO f t w du h o c m
   by_cases I:i=0<;>by_cases L:y=0<;>by_cases l:a=0<;>omega
  have k:d= -1\/d=0\/d=1\/d=2:=by clear*-n c f;omega
  clear v
  rcases E with j|j|j|j<;>by_cases K:y=0<;>by_cases H:i=0 <;>
   rcases k with k|k|k|k<;>grind (liaSteps:=980) -ring
 ·have n:d<=12/\a<=1/\u=0/\D=0 ∧ -3<=r/\r<=18:=by
   clear*-p kO f t w du h o c m
   by_cases I:i=0<;>by_cases L:y=0<;>by_cases l:a=0<;>omega
  have G:e=0->a=1->r=2->False:=by
   intro x l B
   have q:=v (by clear*-x l B f C;omega)
   clear*-q x l B f;omega
  have k:d= -1\/d=0\/d=1\/d=2\/3<=d:=by clear*-c f;omega
  clear v
  rcases E with j|j|j|j<;>by_cases K:y=0<;>by_cases H:i=0 <;>
   by_cases l:a=0<;>first | grind (liaSteps:=1450) -ring | omega
end
lemma eCZ (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (P:0<=b/\b<=i) (n:e=1->y=(if 0<g then 1 else 0))
  (O:l<=2*Z-o) (wk:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wh:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wj:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wc:b=1->a=1->k= -2->0<=R)
  (I:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (t:(k+2*a)%4=0) (S:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4<=v):
  0<=10*k-2*l-10*Z+3*a+6*d-2*o-a%2+34*i-2*b+4*zd+2*v+H:=by
 subst G j
 have U:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have E:=p.leading
 have hh:=p.middle
 have B:0<=y/\y<=1:=by have:=p.source;omega
 have A:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have V:=p.second_factor
 have hf:=p.factor
 have L:=p.wronskian
 have wa (f:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have wd:=p.polar f
  refine⟨wd, ?_⟩
  have hq:=p.second_wronskian
  clear*-hq I wd L V
  by_cases x:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear*-x;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear*-x;omega
   rw[c] at I
   omega
 have wf:a+h=4*d+3*y:=by clear*-hf V;omega
 have w:a<=4*d+3*y+i:=by clear*-wf hh;omega
 have dd: -2*i<=2*d:=by clear*-w E A B;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu U;omega
 have M:0<=k+2*i-m:=by clear*-kk;omega
 have hz:=p.denominator
 have hr:0<=v+2*zd/\g-2<=v+2*zd/\g-g%4<=v+2*zd/\g+g%4-4<=v+2*zd:=by
  clear*-g0 go pay hz
  by_cases q:g%4=3<;>omega
 have W:a%2<=a:=by clear*-E;omega
 have C: -i<=o:=by clear*-w B V A E;omega
 by_contra! J
 have br:10*k-14*Z+3*a+6*d-a%2+34*i-2*b<0:=by
  clear*-J hn hr O;omega
 have x:0< Z:=by
  clear*-br U kk E dd A P W t lI w B
  by_cases ii:i=0<;>by_cases aa:a=0<;>omega
 have hp:=p.quartic
 have ft:=p.GW
 obtain⟨h1,h2⟩:=p.second_companion x
 have h4:4*Z≤π₀+1-y:=by clear*-h2 ft hz B;omega
 have cc:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-hp U hh;omega
 have N:=p.parity37
 rcases cc with aa|mm
 ·have c4:4*Z<=2*m+a+3*i+1-y:=by clear*-h4 aa;omega
  clear*-c4 br E w B A U kd P dd M x t lI
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
   by_cases a1:a=1<;>first | grind (liaSteps:=1700) -ring | omega
 ·have wb:Z<=m+i:=by clear*-h4 mm A B;omega
  have right:Z+g≤ -T:=by
   rcases le_max_iff.mp h1 with h|h
   ·exfalso
    have sl:Z≤ -R:=by clear*-h hz;omega
    have F:m<=10/\k+2*i<=12/\o<=10/\a<=20:=by
     clear*-br sl rl M U A P C E w V B W wb;omega
    clear*-F br sl wb rl kd U A P C E w V B W t wc lI x
    by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
     grind (liaSteps:=2600) -ring
   ·clear*-h;omega
  have tl: -m-i<=T:=by clear*-mm ft A;omega
  have hg:Z+g<=m+i:=by clear*-right tl;omega
  by_cases f:θ-m<(m+1)/2
  ·obtain⟨pp,we⟩:=wa f
   have m0:0< m:=by clear*-hu f;omega
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1->a=0->0< D:=by
    intro h q
    have h1:=lI h q
    unfold D;clear*-h1;omega
   have cu:r<=a-y-i\/3*r<=4*d+2-2*e:=by unfold r;clear*-we;omega
   have se:0<=s/\s<=3:=by unfold s;clear*-g;omega
   have du:0<=D/\0<=u:=by unfold D u;clear*-M tl;omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D;clear*-t;omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u;clear*-pp S V L;omega
   have pm:a+e-i< r+4*s->(a+e-i-r)%2=0:=by
    have sg:4*s<=4*g:=by unfold s;clear*-g0;omega
    intro lt
    have h:=N m0 (by unfold r at lt;clear*-sg lt;omega)
    unfold r;clear*-h;omega
   have nd:e=1->y=0->s=0/\0< r:=by
    intro ee yy
    have z:g=0:=by have:=n ee;clear*-this yy g0;split at this<;>omega
    unfold r s;clear*-z m0;omega
   have K:s=1->g+1<=v+2*zd:=by
    unfold s
    clear*-g0 go pay hz
    intro hs
    by_cases zz:zd<=1<;>omega
   apply lW7 E w A B P bt cu se du ev fl pm nd
   ·intro hs
    have wg:=K hs
    unfold r D u;clear*-J hn O wg right;omega
   ·unfold r s D u;clear*-J hn O hr right;omega
   ·unfold r s D u;clear*-J hn O hr right;omega
  ·have r0:(m+1)/2-i<=a+2*R:=by clear*-pl f;omega
   have F:m<=16/\k+2*i<=18/\a<=8/\g<=6:=by
    clear*-hg M U P A E B V L f r0 br g0 x
    by_cases it:i=0<;>by_cases aa:a=0<;>omega
   have yi:i=1->y=1->0< g:=by
    intro ii yt
    have:=n (by clear*-A ii;omega)
    clear*-this yt
    split at this<;>omega
   clear*-yi F hg right tl U P A E B V L f r0 br g0 x S t wc lI w kd rl
   rcases(show (i=0/\e=0/\b=0)\/(i=0/\e=1/\b=0)\/(i=1/\e=1/\b=0)\/(i=1/\e=1/\b=1) by clear*-A P;omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases(show y=0\/y=1 by clear*-B;omega) with rfl|rfl <;>
    rcases(show a=0\/1<=a by clear*-E;omega) with rfl|wi <;>
    grind (liaSteps:=4500) -ring
