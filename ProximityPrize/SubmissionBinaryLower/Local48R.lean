import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma row48R (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(q:0≤b∧b ≤ i)(ag:e=1 → y=(if 0<g then 1 else 0))(ay:l≤2*Z-o)(ax:l%2=y)(z0:0≤Z)(boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)(ak:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(av:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(aw:b=1 → a=1 → k= -2 → 0≤ R)(ae:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(ac:(k+2*a)%4=0)(ai:(R-T)%4=0)(go:(g-zd)%2=0)(pay:g-zd-(g-zd)%4≤ v) :
  0≤2*k-3*Z+a+2*d-a%2+8*i-b+2*zd+v:=by
 subst G j;have t:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have hl:=p.companion;have ha:=p.leading;have hh:=p.middle;have n:0≤ y∧y≤1:=by have:=p.source;omega
 have f:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have x:=p.second_factor;have hf:=p.factor;have ad:=p.wronskian
 have aj (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have af:=p.polar heavy;refine ⟨af,?_⟩;have hq:=p.second_wronskian;clear*-hq ae af ad x
  by_cases ab:0<θ-(m+1)/2-a-e+i
  .right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear*-ab;omega
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear*-ab;omega
   rw[c] at ae;omega
 have fac:a+h=4*d+3*y:=by clear*-hf x;omega
 have fee:a≤4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -2*i≤2*d:=by clear*-fee ha f n;omega
 have kk:m-2*i≤k:=by clear*-kd;omega
 have pl:=p.polar_lower;have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu t;omega
 have low:0≤k+2*i-m:=by clear*-kk;omega
 have z:=p.denominator;have w:a%2≤ a:=by clear*-ha;omega
 have ar : -i≤ o:=by clear*-fee n x f ha;omega
 have sv:0≤2*zd+v:=by
  clear*-g0 z go pay
  by_cases au:g+zd≤1<;>omega
 have gv:g-2≤2*zd+v:=by clear*-go pay z;omega
 have node:e=1 → (y=0∧g=0)∨(y=1∧0< g):=by
  intro he;have:=ag he;clear*-this g0
  split at this<;>omega
 by_contra! br
 have ab:0< Z:=by clear*-br t kk ha dd f q w sv;omega
 have hp:=p.quartic;have ft:=p.fourth;obtain ⟨h1,h2⟩:=p.second_companion ab;have h4:4*Z≤π₀+1-y:=by clear*-h2 ft z n;omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-hp t hh;omega
 rcases cc with aa|mm
 .have c4:4*Z≤2*m+a+3*i+1-y:=by clear*-h4 aa;omega
  clear*-br c4 t kd ha fee n f q w ac boost sv ak fac
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>omega
 have ao:Z≤ m+i:=by clear*-h4 mm f n;omega
 have tl : -m-i≤T:=by clear*-mm ft f;omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  .exfalso
   clear*-br h z rl ao t kd ha fee n f q w ac boost sv
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>omega
  .clear*-h;omega
 have hg:Z+g≤ m+i:=by clear*-gr tl;omega
 by_cases heavy:θ-m<(m+1)/2
 .obtain ⟨pp,cut⟩:=aj heavy
  have m0:0< m:=by clear*-hu heavy;omega
  let r:=m-4*g;let D:=k+2*i-m;let u:=T+m+i
  have bt:b=1 → 0< D:=by
   intro h;have h1:=boost h (.inr m0);unfold D;clear*-h1;omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r;clear*-cut;omega
  have du:0≤ D∧0≤ u:=by unfold D u;clear*-low tl;omega
  have ev:(r+D-2*i+2*a)%4=0:=by unfold r D;clear*-ac;omega
  have fl:(6*(g%4)+r+2*d+y+i-a-2*u)%8=0:=by
   unfold r u;clear*-pp ai x ad;omega
  have pm:a+e-i< r+4*(g%4) → (a+e-i-r)%2=0:=by
   have sg:4*(g%4)≤4*g:=by clear*-g0;omega
   intro lt;have h:=p.parity37 m0 (by unfold r at lt;clear*-sg lt;omega)
   unfold r;clear*-h;omega
  have nn:2*D-r+3*u+a+2*d-a%2+i-b+2*zd+v-g<0:=by
   unfold r D u;clear*-br gr;omega
  have cap:d≤4∧a≤20∧u=0∧D=0 ∧ -2≤ r∧r≤21:=by
   clear*-ha fee f n q du cu nn dd w gv bt
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have nd:e=1 → y=0 → g=0∧0< r:=by
   intro ee yy;have gz:g=0:=by have:=node ee;clear*-this yy;omega
   unfold r;clear*-gz m0;omega
  let s:=g%4;have sb:0≤ s∧s≤3:=by unfold s;clear*-g;omega
  have al:2*(s%2)-s≤2*zd+v-g:=by
   unfold s;clear*-pay z go;omega
  have ah : -r+a+2*d-a%2+i+2*(s%2)-s<0:=by
   clear*-nn al cap bt q f;omega
  have ap:e=1 → y=0 → s=0∧0< r:=by
   intro ee yy;unfold s;rw[(nd ee yy).1];exact ⟨rfl,(nd ee yy).2⟩
  have am:(r-2*i+2*a)%4=0:=by clear*-ev cap;omega
  have an:(6*s+r+2*d+y+i-a)%8=0:=by unfold s;clear*-fl cap;omega
  have aq:a+e-i< r+4*s → (a+e-i-r)%2=0:=pm;have d4:d≤4:=cap.1;have d0 : -1≤ d:=by clear*-f dd;omega
  clear*-d0 d4 ah ap f ha n cu fee dd sb am an aq
  clear_value s r
  obtain ⟨s0,s3⟩:=sb
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1200) -ring | interval_cases d<;>first | grind (liaSteps:=1000) -ring | interval_cases s<;>omega
 .clear*-br hg t kd ha fee n f q w heavy sv ad x g0
  omega
