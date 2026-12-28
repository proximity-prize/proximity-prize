import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
local macro "om955" xs:ident* : tactic => `(tactic| (clear * - $xs*; omega))
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem uCa6 (hm:0≤ m) (hi:0≤ i∧i≤ e∧e≤1) (ha:0≤ a)
  (hy:0≤ y∧y≤1) (fee:a≤4*d+3*y+i) (bs:0≤ b∧b≤ i) (hz:0≤ zd)
  (hn:0≤ H) (hc:H+i≤1) (even:(k+2*a)%4=0)
  (kd:2*((m+1)/2)-2*i≤k)
  (root0:m=0 → -a-3*i-1+e≤4*R) (rl: -m-2*i-2*a≤4*R)
  (one:b=1→a=1→k= -2→0≤ R) (boost:b=1→(a=0∨0< m)→m+1≤ k+2*i)
  (br:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0)
  (angle:(k+4*H-2*a-4*R)%8=0) (tilt:(o+2*g-l-2*a-4*R)%8=0)
  (go:(g-zd)%4=0) (ho:o=2*d+y) (eq:l=2*Z-o)
  (h:Z≤ -(zd+R)) (pos:0< Z)
  (rate:4*Z≤2*m+a+3*i+1-y∨Z≤ m+i):False:=by
 let D:=k+2*i-m
 let w:= -R-Z-zd
 have H0:0≤ w:=by unfold w;(om955 h)
 have cd:0≤ D:=by unfold D;(om955 kd)
 have hb:b=1→(a=0∨0< m)→1≤ D:=by unfold D;(om955 boost)
 have pd: -i≤ d:=by (om955 fee hi hy ha)
 have apt:a%2≤ a:=by (om955 ha)
 have loose:48*(D-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0 ∨
   12*(D-b)+i+a+3*d-2*y-2*(a%2)+5*w+6*zd+H<0:=by
  unfold D w
  clear * - rate br rl
  rcases rate with x|x
  ·left;omega
  ·right;omega
 have no:(D-b<0∧b=1∧D=0∧i=1∧m=0∧k= -2∧H=0)∨b≤ D:=by
  by_cases q:b≤ D
  ·exact .inr q
  ·left
   have bt:b=1:=by (om955 q cd bs hi)
   have mt:m=0:=by (om955 q cd bs hi hm hb bt)
   unfold D at q cd ⊢
   (om955 q cd bs hi mt hc hn)
 rcases no with ⟨neg,b1,d0,i1,m0,k2,h0⟩|ok
 ·have cr: -a-3≤4*R:=by have v:=root0 m0;(om955 v i1 hi)
  have ban:3≤ a:=by
   (om955 ha i1 m0 k2 even one b1 pos hz h)
  have mini:3+a+6*d-4*y-4*(a%2)+30*w+32*zd<24:=by
   unfold w;(om955 cr br m0 k2 i1 b1 h0)
  have small:a≤13∧zd=0∧R= -Z:=by
   unfold w at mini H0
   (om955 mini ban hz H0 hy fee i1)
  obtain ⟨le,u0,r0⟩:=small
  have forced:a=9∧Z=3:=by
   clear * - br cr k2 h0 r0 u0 b1 i1 ban le fee hy pos angle even
   grind (liaSteps:=700) -ring
  clear * - forced eq ho tilt go u0 r0 br k2 i1 b1 h0 fee hy
  omega
 ·rcases loose with lo|lo
  ·have data:D=b∧m≤1∧a≤12∧zd≤5:=by
    clear * - lo ok hm hi ha hy fee hn hz
    grind (liaSteps:=700) -ring
   unfold D at data
   have cases:(m=0∧i=0∧b=0∧k=0)∨(m=0∧i=1∧b=0∧k= -2) ∨
     (m=1∧i=1∧b=1∧k=0):=by
    clear * - data even kd hm hi bs
    grind (liaSteps:=500) -ring
   clear * - cases data hm hi ha hy fee bs hn hc even kd root0 rl br h pos rate hz eq tilt go ho
   rcases cases with c|c|c
   ·clear * - c data hi ha hy fee hn even root0 rl br h pos rate hz
    grind (liaSteps:=1000) -ring
   ·have forced:a=1∧y=1∧Z=1∧R= -1∧zd=0:=by
     clear * - c data hi ha hy fee hn even root0 rl br h pos rate hz
     grind (liaSteps:=1000) -ring
    (om955 forced eq tilt go ho)
   ·clear * - c data hi ha hy fee hn even rl br h pos rate hz
    grind (liaSteps:=1000) -ring
  ·have d0:b=D∧w=0∧zd=0∧a≤5:=by
    clear * - lo hm ok H0 hz ha fee pd hi hy hn apt
    grind (liaSteps:=500) -ring
   have ze:Z= -R∧zd=0∧k=b-2*i+m:=by
    unfold D w at d0;(om955 d0)
   have bound:m≤3:=by
    (om955 ze br rl h ha fee hy hn apt hi hz d0)
   have tight:2*o+2*Z-2*a=8*((o+Z-a)/4):=by
    (om955 ze tilt ho eq go)
   obtain ⟨_,_,_,small⟩:=d0
   clear * - bound small ze hm hi ha hy fee bs hn hc even kd root0 rl br angle ho pos tight
   by_cases mm:m=0
   ·by_cases it:i=0<;>grind (liaSteps:=900) -ring
   by_cases it:i=0
   ·grind (liaSteps:=900) -ring
   clear * - bound small ze hm hi ha hy fee bs hn even kd rl br pos mm it
   have mi:m=1:=by grind (liaSteps:=800) -ring
   have a4:a=0∨a=2∨a=4:=by (om955 small ze mi it hi bs kd even ha)
   rcases a4 with u|u|u<;>grind (liaSteps:=800) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s D u:ℤ}
theorem uCNc (ha:0≤a) (fee:a≤4*d+3*y+i) (hi:0 ≤ i∧i≤e∧e≤1)
  (hy:0≤y∧y≤1) (bs:0≤b∧b ≤ i) (boost:b=1 → 0< D)
  (cut:r≤a-y-i∨3*r≤4*d+2-2*e)
  (se:0 ≤ s∧s≤3) (du:0≤D∧0≤u) (even:(r+D-2*i+2*a)%4=0)
  (flat:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (pm:a+e-i< r+4*s → (a+e-i-r)%2=0)
  (node:e=1 → y=0 → s=0∧0< r)
  (hH:0≤H∧H+i≤1) (angle:(3*r+D+4*H-4*d-2*y)%8=0)
  (loss:24*D-9*r+30*u+7*a+12*d-y-4*(a%2)-3*i-24*b+2*s+2*H<0) :
  False:=by
 have blo : -i≤ d:=by (om955 ha fee hy hi)
 have ss:s=0∨s=1∨s=2∨s=3:=by (om955 se)
 have apr:a%2≤ a:=by (om955 ha)
 have db:b≤ D:=by (om955 hi du bs boost)
 rcases cut with h|h
 ·have cap:d≤1∧a≤8∧u=0∧D=b ∧ -2≤ r∧r≤8:=by
   (om955 ha fee hi hy bs du h loss blo apr se hH db)
  clear * - cap h loss hi hy bs fee ha se hH even flat pm node angle ss blo
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1400) -ring | interval_cases d<;>grind (liaSteps:=1900) -ring
 ·have cap:a≤1∧D=b∧u=0 ∧ -2≤4*d-3*r∧4*d-3*r≤2:=by
   (om955 ha hi hy bs du h loss apr se db hH)
  have p:(a+e-i-r)%2=0∨r+4*s≤ a+e-i:=by
   by_cases lt:a+e-i< r+4*s
   ·exact Or.inl (pm lt)
   ·exact Or.inr (le_of_not_gt lt)
  clear pm
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1800) -ring | rcases ss with ns|ns|ns|ns<;>grind (liaSteps:=2400) -ring
end
section
theorem row48F (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (angle:(k+4*H-2*a-4*R)%8=0) (tilt:(o+2*g-l-2*a-4*R)%8=0)
  (pole:0< Z → l=2*Z-o) :
  0≤12*k-l-13*Z+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  clear * - hq sharp pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    (om955 pos)
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by (om955 pos)
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by (om955 hf ho)
 have fee:a≤4*d+3*y+i:=by (om955 fac hh)
 have dd : -2*i≤2*d:=by (om955 fee ha hi hy)
 have kk:m-2*i≤k:=by (om955 kd)
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by (om955 pl hu hm)
 have low:0≤k+2*i-m:=by (om955 kk)
 have hz:=p.denominator
 have apr:a%2≤ a:=by (om955 ha)
 have cheap : -i≤ o:=by (om955 fee hy ho hi ha)
 by_contra! bad
 have br:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0:=by
  (om955 bad rel ho)
 have gv:g%4≤ zd:=by (om955 go hz)
 have yi:e=1 → (y=0∧g=0)∨(y=1∧0< g):=by
  intro he
  have:=at_node he
  clear * - this g0
  split at this<;>omega
 have pos:0< Z:=by
  by_contra! h
  have low0:m=0∧k=0∧i=0∧a=0∧y=1∧d=0∧R=0∧Z=0∧zd≤1:=by
   clear * - br hm kk ha dd hi bs apr even boost fee hy rl hz hn one kd h
   grind (liaSteps:=1200) -ring
  clear * - low0 rel bad ho go tilt bs hz hn
  omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z≤π₀+1-y:=by (om955 h2 ft hz hy)
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by (om955 hp hm hh)
 have root0 (mm:m=0) : -a-3*i-1+e≤4*R:=by
  (om955 ro hp mm hi hh ha)
 have parity:=p.parity37
 have eq:=pole pos
 have right:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   have rate:4*Z≤2*m+a+3*i+1-y∨Z≤ m+i:=by (om955 cc h4 hi hy)
   exact uCa6 hm hi ha hy fee bs hz hn hc even kd root0 rl one boost br angle tilt go ho eq h pos rate
  ·(om955 h)
 have small:m=0 → -i≤ T → False:=by
  intro m0 tl
  have hot:i=1∧e=1∧Z=1∧g=0∧y=0∧T= -1:=by
   clear * - right m0 tl hi g0 yi pos; by_cases eq:i=1<;>omega
  clear * - hot br low bs ha fee one even flat boost rl hn hz m0
  grind (liaSteps:=1100) -ring
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by (om955 h4 aa)
  have full:4*m+4*i-e≤2*m+a+3*i:=by (om955 aa hp)
  have cap:m=0∧k= -2∧i=1:=by
   have weak:48*(k+2*i-m-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0:=by
    (om955 br c4 rl)
   have m0:m=0:=by
    by_contra mn
    have db:b≤ k+2*i-m:=by clear * - boost mn hm hi bs low; grind -ring
    clear * - weak db mn hm hi bs fee full kd hy hz hn ha
    grind (liaSteps:=700) -ring
   have lowr:=root0 m0
   have w:48*k+2*a+12*d+7*y-18+3*e+102*i-48*b-8*(a%2)<0:=by
    (om955 lowr c4 br m0 hz hn)
   have kc:k≤0:=by (om955 w hi bs fee hy ha)
   have ke:k=0∨k= -2∧i=1:=by (om955 kc hi even kd m0)
   rcases ke with ke|ke
   ·have ae:a%2=0:=by (om955 ke even)
    have i0:i=0:=by (om955 ke ae w hi bs fee hy ha)
    have ad:4≤ a∧1≤ d:=by (om955 i0 m0 ae pos c4 fee hy)
    (om955 i0 ad w ke ae hi bs hy)
   ·exact ⟨m0,ke⟩
  exact small cap.1 (by om955 tp cap)
 ·have hg0:Z≤ m+i:=by (om955 h4 mm hi hy)
  have tl : -m-i≤T:=by (om955 mm ft hi)
  have hg:Z+g≤ m+i:=by (om955 right tl)
  by_cases heavy:θ-m<(m+1)/2
  ·obtain ⟨pp,cut⟩:=hard heavy
   have m0:0< m:=by (om955 hu heavy)
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1 → 0< D:=by
    intro h
    have h1:=boost h (.inr m0)
    unfold D; (om955 h1)
   have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; (om955 cut)
   have se:0≤ s∧s≤3:=by unfold s; (om955 g)
   have du:0≤ D∧0≤ u:=by unfold D u; (om955 low tl)
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; (om955 even)
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u; (om955 pp flat ho hθ)
   have pm:a+e-i< r+4*s → (a+e-i-r)%2=0:=by
    have sg:4*s≤4*g:=by unfold s; (om955 g0)
    intro lt
    have h:=parity m0 (by unfold r at lt; om955 sg lt)
    unfold r; (om955 h)
   have nd:e=1 → y=0 → s=0∧0< r:=by
    intro ee yy
    have z:g=0:=by have:=at_node ee; clear * - this yy g0; split at this<;>omega
    unfold r s; (om955 z m0)
   have an:(3*r+D+4*H-4*d-2*y)%8=0:=by
    unfold r D; (om955 pp angle hθ ho)
   apply uCNc ha fee hi hy bs bt cu se du ev fl pm nd ⟨hn,hc⟩ an
   unfold r s D u; (om955 br gv right pp ho hθ)
  ·have r0:(m+1)/2-i≤ a+2*R:=by (om955 pl heavy)
   have m0:0< m:=by
    by_contra! z
    exact small (by om955 z hm) (by om955 z tl)
   have np:b≤ k+2*i-m:=by clear * - boost hi bs m0 low; by_cases bb:b=1<;>omega
   have nn:24*g+7*a-7*y-4*(a%2)-3*i-24*b+2*zd+24*(k+2*i-m)+2*H<0:=by
    (om955 hg hθ ho heavy r0 br)
   have cap:g=0∧a≤1∧k+2*i-m=b∧Z=m+i∧T= -m-i:=by
    clear * - nn hg right tl hm hi ha hy ho hθ heavy r0 br g0 pos np hn hz
    omega
   have par:(y+m+i-a)%2=0:=by
    (om955 cap ho flat tilt eq)
   have forced:y=1∧a=1∧e=0∧i=0∧b=0∧m%2=0:=by
    have pm:=parity m0
    clear * - nn cap hi hy ha bs even par yi hz hn m0 pm
    grind (liaSteps:=700) -ring
   have contr:=parity m0 (by om955 forced m0)
   (om955 forced contr)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
private theorem low49F (fee:a≤4*d+3*y+i) (hi:0≤ i∧i≤ e∧e≤1)
  (hy:0≤ y∧y≤1) (hm:0≤ m) (hn:0≤ H)
  (kk:m-2*i≤ k) (even:(k+2*a)%4=0)
  (light:4*Z≤2*m+a+3*i+1-y)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have cap:3*m+9*(k+2*i-m)<3*(a%2)+3-3*i:=by omega
 have mz:m=0∧k= -2*i:=by (om955 cap kk hi hm even)
 have ev:(a+3*i)%2=0:=by (om955 even mz)
 have b1:4*Z≤ a+3*i:=by (om955 light ev mz hy)
 have aa:a%2=i:=by (om955 ev hi)
 have tt:(a+3*i)%4=0:=by
  clear * - ba hi fee hy b1 mz aa hn
  by_contra nx
  have:=show 4*Z+1≤ a+3*i by omega
  omega
 have hh:a≤4*d+i:=by (om955 fee hy tt)
 (om955 ba b1 aa hh hn mz)
private theorem uCXG (ha:0≤ a) (fee:a≤4*d+3*y+i) (hi:0≤ i∧i≤ e∧e≤1)
  (hy:0≤ y∧y≤1) (hm:0≤ m) (hn:0≤ H)
  (kk:m-2*i≤ k) (even:(k+2*a)%4=0)
  (z:Z≤ m+i) (zr:Z≤ -R) (rl : -m-2*i-2*a≤4*R)
  (angle:(k+4*H-2*a-4*R)%8=0)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have cap:4*d-3*(a%2)+3*i+9*(k+2*i-m)+3*H<0:=by (om955 z zr rl ba)
 have dn:0≤ d:=by
  by_contra! h
  have:a=0∧i=1:=by (om955 ha fee hy hi h)
  (om955 this fee hm kk hn hy ba zr rl)
 have eq:d=0∧a%2=1∧i=0∧H=0∧k=m:=by (om955 cap kk hi hn dn)
 have km:m=2∧a=3:=by (om955 eq kk even ba fee hy hm ha zr rl)
 (om955 eq km angle ba zr rl)
private theorem uD0J (ha:0≤ a) (fee:a≤4*d+3*y+i) (hi:0≤ i∧i≤ e∧e≤1)
  (hy:0≤ y∧y≤1) (hm:0≤ m) (hn:0≤ H)
  (kk:m-2*i≤ k) (even:(k+2*a)%4=0)
  (pe:0< m → a+e-i< m → (a+e-i-m)%2=0)
  (angle:(k+4*H-2*a-4*R)%8=0)
  (hg:Z+g≤ m+i)
  (cut:((m-4*g≤ a-y-i)∧2*R=2*d+y+2*g-m-i-a)∨3*(m-4*g)≤4*d+2-2*e)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have nn:9*(k+2*i-m)-3*(m-4*g)+2*a+4*d-3*(a%2)+i+3*H<0:=by (om955 ba hg)
 rcases cut with ⟨le,eq⟩|le
 ·have eq1:i=0∧a%2=1∧H=0∧k=m∧m-4*g=a-y :=
   by (om955 le nn kk hi fee hn)
  have eq2:y=1∧a=4*d+3:=by (om955 le nn eq1 even fee hy)
  (om955 angle eq1 eq2 eq)
 ·have eq1:i=0∧H=0∧k=m∧a=1∧e=0∧3*(m-4*g)=4*d+2:=by
   clear * - le nn kk hi ha hn even
   have low:k=m-2*i∧H=0∧a≤1:=by omega
   by_cases z:a=0<;>by_cases q:i=0<;>omega
  have mm:2≤ m:=by (om955 hm eq1 even)
  have:=pe (by omega) (by omega)
  (om955 this eq1 even)
theorem row49F (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (angle:(k+4*H-2*a-4*R)%8=0) (tilt:(o+2*g-l-2*a-4*R)%8=0)
  (pole:0< Z → l=2*Z-o) :
  0≤9*k-l-10*Z+2*a+4*d-o-3*(a%2)+31*i+3*H:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have hθ:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have hy:0≤ y∧y≤1:=by have:=p.source; (om955 this)
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;(om955 this)
 have fac:a+h=4*d+3*y:=by (om955 hf ho)
 have fee:a≤4*d+3*y+i:=by (om955 fac hh)
 have dd : -i≤ d:=by (om955 fee ha hi hy)
 have kk:m-2*i≤ k:=by (om955 kd)
 have az:a%2≤ a:=by (om955 ha)
 have cheap:a%2≤ d+y+i:=by (om955 fee ha hi hy)
 have rl : -m-2*i-2*a≤4*R:=by (om955 pl hu hm)
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  (om955 this ft hz hy)
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·(om955 hz hp hy ha hi)
 by_contra! bad
 have ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0:=by
  (om955 bad rel)
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by (om955 hm hh hp)
 rcases sq with light|heavy
 ·exact low49F fee hi hy hm hn kk even (by om955 tight light) ba
 have tt : -m-i≤T:=by (om955 ft heavy hi)
 have hz0:Z≤ m+i:=by (om955 tight heavy hi hy)
 have pos:0< Z:=by
  clear * - ba kk ha hm hi hn fee hy dd even
  by_cases ii:i=0<;>by_cases aa:a=1<;>omega
 have hg:Z+g≤ m+i:=by
  rcases le_max_iff.mp (pc pos).1 with h|h
  ·exact (uCXG ha fee hi hy hm hn kk even hz0 (by om955 h hz) rl angle ba).elim
  ·(om955 h tt)
 apply uD0J ha fee hi hy hm hn kk even pe angle hg _ ba
 by_cases q:θ-m<(m+1)/2
 ·have eq:=po q
  clear * - sharp hq hθ ho eq
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    (om955 pos)
   omega
  ·left;omega
 ·right
  have eg:e=1 → y=1 → 0< g:=by
   intro ee yy
   have:=at_node ee
   clear * - this yy;split at this<;>omega
  clear * - eg hi hy ho hθ g0 q
  by_cases ee:e=1<;>by_cases yy:y=1<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row50F (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (angle:(k+4*H-2*a-4*R)%8=0) (tilt:(o+2*g-l-2*a-4*R)%8=0)
  (pole:0< Z → l=2*Z-o) :
  0≤17*k-l-20*Z+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H:=by
 have old:=row48F p g0 gg yy bs at_node rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go angle tilt pole
 have prior:=row49F p g0 gg yy bs at_node rel par z0 (fun u v => boost u (.inl v)) tiny hn hc ex hex site tp ro one sharp even flat go angle tilt pole
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have hθ:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have hy:0≤ y∧y≤1:=by have:=p.source; (om955 this)
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; (om955 this)
 have fac:a+h=4*d+3*y:=by (om955 hf ho)
 have fee:a≤4*d+3*y+i:=by (om955 fac hh)
 have dd : -i≤ d:=by (om955 fee ha hi hy)
 have kk:m-2*i≤ k:=by (om955 kd)
 have az:a%2≤ a:=by (om955 ha)
 have rl : -m-2*i-2*a≤4*R:=by (om955 pl hu hm)
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  (om955 this ft hz hy)
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·(om955 hz hp hy ha hi)
 by_contra! neg
 have bad:17*k-22*Z+5*a+6*d-2*y-3*(a%2)+56*i-8*b+zd+2*R+4*H<0:=by
  (om955 neg rel ho)
 have pos:0< Z:=by
  by_contra! z1
  have low:k=m∧m=0∧i=0∧d=0∧a=0∧R=0∧zd≤1∧y=1:=by
   (om955 z1 z0 bad rl kk bs hy hi hz hn ha az fee hm even)
  clear * - z1 z0 low go tilt ho neg rel bs hz hn
  omega
 have lz:=pole pos
 have owe:8*k-10*Z+3*a+2*d-2*y+25*i-8*b+zd+2*R+H<0:=by
  (om955 neg prior ho)
 have od:a%2≤1:=by omega
 have step:m+b≤k+2*i∨m=0:=by (om955 hm hi bs boost kk)
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by (om955 hm hh hp)
 by_cases light:π₀≤2*m+a+3*i
 ·have mz:m=0∧k= -2*i:=by
   have cap:34*(k-m+2*i)+10*m+4*d+6*i-16*b+y+e<18:=by
    (om955 bad ro tight light fee hz hn od)
   (om955 cap kk step hm bs hi hy dd even)
  have ev:a%2=i∧(a+3*i)%2=0:=by (om955 even mz hi)
  have exactz:4*Z=a+3*i:=by
   have ce:4*Z≤ a+3*i:=by (om955 light tight mz hy ev)
   by_contra ne
   have tiny:4*Z+2≤ a+3*i:=by (om955 ne ce ev)
   have dn:d≥0:=by (om955 pos tiny fee hi hy)
   (om955 tiny dn bad ro light mz ev hz hn bs hi hy fee)
  have rl0 : -Z≤ R ∧ -Z≤ T:=by (om955 exactz light mz ro ft hi)
  have dd0:Z≤ d+i:=by (om955 exactz fee hy)
  have il:i=1∧H=0:=by
   (om955 exactz pos dd0 mz ev rl0 bad hz hn hi bs hy hc)
  have cp:g%4=0∧(R+Z)%4=0:=by
   have:=(pc pos).1
   (om955 this flat go rl0 g0 hz)
  have congr:Z%2=1∧y=0∧(2*d+Z+3)%4=0:=by
   (om955 exactz il mz cp tilt angle hy ho lz)
  have b1:b=1:=by (om955 congr bad il mz ev exactz dd0 rl0 cp hz pos bs)
  have rr:R= -Z∧d≤3:=by
   (om955 congr bad il mz ev exactz dd0 rl0 cp hz pos b1)
  have dn:0≤ d:=by (om955 dd0 il pos)
  clear * - rr congr il mz ev exactz dd0 pos bad hz old ho lz b1 dn
  have du:=rr.2
  interval_cases d<;>omega
 have heavy:=sq.resolve_left light
 have tt : -m-i≤T:=by (om955 heavy ft hi)
 have zz:Z≤ m+i:=by (om955 heavy tight hi hy)
 have pm:0< m:=by (om955 light heavy hm hi ha)
 have sk:=step.resolve_right (ne_of_gt pm)
 have hg:Z+g≤ m+i:=by
  rcases le_max_iff.mp (pc pos).1 with r|r
  ·have br:m+28*(m+i-Z)+6*i+18*b+34*(k-m+2*i-b)+5*(4*R+m+2*i+2*a)+
      12*d+18*zd+8*H<10:=by
    (om955 bad r od hy)
   have n:0≤ d:=by
    by_contra! h
    have a0:a=0:=by (om955 fee ha h hi hy)
    clear * - a0 br zz sk dd hz hn rl hi bs pm r pos h
    omega
   have fix:d=0∧Z=m+i∧H=0∧k=m-2*i∧zd=0∧4*R+m+2*i+2*a≤1∧a≤3+i:=by
    clear * - br zz sk hz hn rl hi bs pm n fee hy even
    omega
   have eq:m=2∧R= -m-i∧a=3+i:=by
    (om955 fix r pm rl even hi)
   (om955 eq fix angle)
  ·(om955 r tt)
 let w:=4*R+m+2*i+2*a
 have wn:0≤ w:=by unfold w;(om955 rl)
 have pr:(2*m≤ w∧3*m≤4*d+2*y+4*g)∨4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have eq:=po q
   right; (om955 eq hθ ho)
  ·left;(om955 q pl ho hθ)
 have sx:4*d+4*y-4*g-2*a-w+m+2*i≤0∨2*y-8*g-w+2*m+2*e-2≤0:=by
  unfold w
  clear * - sharp hq hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    (om955 pos)
   omega
  ·left;omega
 have old2:0≤12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H:=by
  (om955 lz old ho)
 have pr2:0≤9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H:=by
  (om955 lz prior)
 have gap:4+4*d+4*g+2*(a%2) ≤ m+2*a+w:=by
  unfold w
  clear * - pr2 old2 bad hg sk hn bs
  omega
 have cap:34*(k-m+2*i-b)+44*(m+i-g-Z)+18*b+44*g+8*a+12*d+w <
    11*m+2*i+4*y+6*(a%2):=by
  unfold w
  clear * - bad hz hn
  omega
 rcases pr with small|eqm
 ·have eq:k=m-2*i∧g=0∧Z=m+i∧a≤1:=by
   clear * - cap small sk hg ha az bs hi hy g0
   by_cases aa:2≤ a<;>omega
  have y1:y=1:=by
   clear * - eq cap gap small sk hi hy ha bs
   omega
  have e0:e=0∧i=0:=by
   by_contra x
   have:=at_node (by om955 x hi)
   clear * - this y1 eq;split at this<;>omega
  have am:a=1∧m≥2∧m%2=0:=by
   (om955 eq e0 tilt even ho lz y1 pm ha)
  have:=pe pm (by om955 e0 am)
  (om955 this am e0)
 rcases sx with small|large
 ·have mg:m-4*g≤ a-y-i:=by (om955 small eqm)
  have lo:y=1∧a=4*d+3+i∧k=m-2*i+b∧Z=m+i-g∧m-4*g=a-y-i∧H=0:=by
   unfold w at eqm
   clear * - owe eqm mg sk hg fee hz hn hy
   omega
  have sharp0:0≤3*i+9*b-3*(a%2)∧3*i+9*b-3*(a%2)<1:=by
   unfold w at eqm
   clear * - lo eqm pr2 bad hz
   omega
  (om955 lo sharp0 bs hi)
 ·have ea:a≤1:=by
   clear * - cap eqm large hg sk ha g0 bs hi hy od
   omega
  (om955 ea gap eqm hy ha)
