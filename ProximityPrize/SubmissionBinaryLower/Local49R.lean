import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma row49R (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(q:0≤b∧b ≤ i)(al:e=1 → y=(if 0<g then 1 else 0))(aA:l≤2*Z-o)(az:l%2=y)(z0:0≤Z)(boost:b=1 → a=0 → m+1≤k+2*i)(ai:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(ay:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(aj:b=1 → a=1 → k= -2 → 0≤ R)(ag:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(ac:(k+2*a)%4=0)(ao:(R-T)%4=0)(go:(g-zd)%2=0)(pay:g-zd-(g-zd)%4≤ v) :
  0≤3*k-5*Z+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v:=by
 subst G j
 have t:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have n:0≤ y∧y≤1:=by have:=p.source;omega
 have f:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have ho:=p.second_factor
 have hf:=p.factor
 have ae:=p.wronskian
 have ap (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have ak:=p.polar heavy
  refine ⟨ak,?_⟩
  have hq:=p.second_wronskian
  clear*-hq ag ak ae ho
  by_cases ad:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear*-ad;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear*-ad;omega
   rw[c] at ag
   omega
 have fac:a+h=4*d+3*y:=by clear*-hf ho;omega
 have fee:a≤4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -2*i≤2*d:=by clear*-fee ha f n;omega
 have w:m-2*i≤k:=by clear*-kd;omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu t;omega
 have low:0≤k+2*i-m:=by clear*-w;omega
 have hz:=p.denominator
 have ab:a%2≤ a:=by clear*-ha;omega
 have aw : -i≤ o:=by clear*-fee n ho f ha;omega
 have z:0≤7*zd+3*v:=by
  clear*-g0 hz go pay
  by_cases ax:g+zd≤1<;>omega
 have gv:3*g-6≤7*zd+3*v:=by clear*-go pay hz;omega
 have node:e=1 → (y=0∧g=0)∨(y=1∧0< g):=by
  intro he
  have:=al he
  clear*-this g0
  split at this<;>omega
 by_contra! br
 have ad:0< Z:=by clear*-br t w ha dd f q ab z;omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion ad
 have h4:4*Z≤π₀+1-y:=by clear*-h2 ft hz n;omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-hp t hh;omega
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear*-h4 aa;omega
  have ah:2*m+3*a+16*d+13*i-8*b+5*y<5+8*(a%2):=by
   clear*-br z w c4;omega
  clear*-ah br c4 t kd ha fee n f q ab ac boost z ai fac dd hh w z0
  have af:i=1 → y=0 → a>0 → False:=by
   intro x yy aa
   have nd:0≤ d:=by clear*-x yy aa fee;omega
   have am:a=1∧m≤2:=by
    clear*-nd x yy aa ah q t
    have:a%2≤1:=by omega
    omega
   have kb:k= -2∨2≤ k:=by clear*-ac am w t x;omega
   clear*-br c4 x yy am kb nd z q w
   omega
  clear*-af br c4 t kd ha fee n f q ab ac boost z ai fac dd hh w z0
  by_cases x:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>first | exact af (by omega) (by omega) (by omega) | omega | grind (liaSteps:=1500) -ring
 have au:Z≤ m+i:=by clear*-h4 mm f n;omega
 have tl : -m-i≤T:=by clear*-mm ft f;omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   clear*-br h hz rl au t kd ha fee n f q ab ac boost z dd hh w z0 fac
   by_cases x:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>first | omega | (by_cases aj:a=1<;>by_cases mm:m=0<;>omega) | grind (liaSteps:=2000) -ring
  ·clear*-h;omega
 have hg:Z+g≤ m+i:=by clear*-gr tl;omega
 by_cases heavy:θ-m<(m+1)/2
 ·obtain ⟨pp,cut⟩:=ap heavy
  have m0:0< m:=by clear*-hu heavy;omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1 → a=0 → 0< D:=by
   intro h a0
   have h1:=boost h a0
   unfold D;clear*-h1;omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r;clear*-cut;omega
  have du:0≤ D∧0≤ u:=by unfold D u;clear*-low tl;omega
  have ev:(r+D-2*i+2*a)%4=0:=by unfold r D;clear*-ac;omega
  have fl:(6*(g%4)+r+2*d+y+i-a-2*u)%8=0:=by
   unfold r u;clear*-pp ao ho ae;omega
  have pm:a+e-i< r+4*(g%4) → (a+e-i-r)%2=0:=by
   have sg:4*(g%4)≤4*g:=by clear*-g0;omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt;clear*-sg lt;omega)
   unfold r;clear*-h;omega
  have nn:3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*zd+3*v-3*g<0:=by
   unfold r D u;clear*-br gr;omega
  have cap:d≤4∧a≤7∧u≤1∧D≤1 ∧ -4≤ r∧r≤6:=by
   clear*-ha fee f n q du cu nn dd ab gv bt
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>first | omega | (by_cases aj:a=1<;>by_cases mm:m=0<;>omega) | grind (liaSteps:=2000) -ring
  let s:=g%4
  have sb:0≤ s∧s≤3:=by unfold s;clear*-g;omega
  have aq:7*(s%2)-3*s≤7*zd+3*v-3*g:=by
   unfold s;clear*-pay hz go;omega
  have an:3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*(s%2)-3*s<0:=by
   clear*-nn aq;omega
  have ar:(6*s+r+2*d+y+i-a-2*u)%8=0:=fl
  have av:a+e-i< r+4*s → (a+e-i-r)%2=0:=pm
  have d4:d≤4:=cap.1
  have d0 : -1≤ d:=by clear*-f dd;omega
  clear*-d0 d4 an f ha n cu fee dd sb ev ar av bt q du cap
  clear_value s r D u
  obtain ⟨s0,s3⟩:=sb
  by_cases x:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1200) -ring | interval_cases d<;>first | grind (liaSteps:=1000) -ring | interval_cases s<;>omega
 ·clear*-br hg t kd ha fee n f q ab heavy z ae ho g0 w
  grind (liaSteps:=1600) -ring
