import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row49Q (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:k%2=0) (flat:(R+T)%2=0) (pay:g-zd-(g-zd)%2≤ v) :
  0≤7*k-4*l-2*Z+2*a+4*d-3*o+25*i-3*b+4*zd+2*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have cheap:a%2≤ d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have budget:0≤2*d+y+i:=by clear * - fee ha hy hi;omega
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  clear * - hq sharp pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have sv:0≤4*zd+2*v:=by
  clear * - g0 hz pay
  by_cases small:g+zd≤1<;>omega
 have gv:2*g-2≤4*zd+2*v:=by clear * - pay hz; omega
 by_contra! br
 have neg:7*k-10*Z+2*a+6*d+y+25*i-3*b+4*zd+2*v<0:=by
  clear * - br rel ho;omega
 have pos:0< Z:=by clear * - neg hm kk ha dd hi hy bs sv; omega
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - tight aa; omega
  have mini:m+2*d+y≤1:=by clear * - neg sv kk c4 fee hi bs; omega
  clear * - neg c4 hm kd ha fee hy hi bs even boost sv fac dd hh kk pos mini
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
   first | omega | grind (liaSteps:=1200) -ring
 have hg0:Z≤ m+i:=by clear * - tight mm hi hy; omega
 have tl : -m-i≤T:=by clear * - mm ft hi; omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   have cap:2*a≤2*m+2*i+4*d+3*y-e:=by clear * - mm hp fac;omega
   have mini:3*m+3*e<7*y:=by clear * - neg h hz rl cap kk sv bs;omega
   clear * - neg h hz rl hg0 hm kd ha fee hy hi bs even boost sv dd hh kk pos fac mini cap
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
    first | omega | grind (liaSteps:=1200) -ring
  ·clear * - h; omega
 have hg:Z+g≤ m+i:=by clear * - gr tl; omega
 by_cases heavy:θ-m<(m+1)/2
 ·obtain ⟨pp,cut⟩:=hard heavy
  have m0:0< m:=by clear * - hu heavy; omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1 → a=0 → 0< D:=by
   intro h a0
   have h1:=boost h a0
   unfold D; clear * - h1; omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
  have du:0≤ D∧0≤ u:=by unfold D u; clear * - kk tl; omega
  let s:=g%2
  have ev:(r+D)%2=0:=by unfold r D; clear * - even; omega
  have fl:(2*s+r+2*d+y+i-a+2*u)%4=0:=by
   unfold s r u; clear * - pp flat ho hθ; omega
  have adj:2*g-2*s≤4*zd+2*v:=by
   unfold s; clear * - pay hz; omega
  have force:7*D-3*r+10*u+2*a+6*d+y+i-3*b-2*s<0:=by
   unfold r D u; clear * - neg gr adj;omega
  have sb:0≤ s∧s≤1:=by unfold s; clear * - g;omega
  have pm:a+e-i< r+4*s → (a+e-i-r)%2=0:=by
   have sg:4*s≤4*g:=by unfold s;clear * - g0;omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt; clear * - sg lt; omega)
   unfold r; clear * - h; omega
  clear * - force hi ha hy cu fee dd sb ev fl pm bt bs du
  clear_value s r D u
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases ss:s=0 <;>
   first | omega | grind (liaSteps:=1200) -ring
 ·clear * - neg hg hm kd ha fee hy hi bs heavy sv hθ ho g0 kk boost even pos
  grind (liaSteps:=1600) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row48R (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4≤ v) :
  0≤2*k-3*Z+a+2*d-a%2+8*i-b+2*zd+v:=by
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
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have apr:a%2≤ a:=by clear * - ha; omega
 have cheap : -i≤ o:=by clear * - fee hy ho hi ha; omega
 have sv:0≤2*zd+v:=by
  clear * - g0 hz go pay
  by_cases small:g+zd≤1<;>omega
 have gv:g-2≤2*zd+v:=by clear * - go pay hz; omega
 have node:e=1 → (y=0∧g=0)∨(y=1∧0< g):=by
  intro he
  have:=at_node he
  clear * - this g0
  split at this<;>omega
 by_contra! br
 have pos:0< Z:=by clear * - br hm kk ha dd hi bs apr sv; omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z≤π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - h4 aa; omega
  clear * - br c4 hm kd ha fee hy hi bs apr even boost sv tiny fac
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>omega
 have hg0:Z≤ m+i:=by clear * - h4 mm hi hy; omega
 have tl : -m-i≤T:=by clear * - mm ft hi; omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   clear * - br h hz rl hg0 hm kd ha fee hy hi bs apr even boost sv
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>omega
  ·clear * - h; omega
 have hg:Z+g≤ m+i:=by clear * - gr tl; omega
 by_cases heavy:θ-m<(m+1)/2
 ·obtain ⟨pp,cut⟩:=hard heavy
  have m0:0< m:=by clear * - hu heavy; omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1 → 0< D:=by
   intro h
   have h1:=boost h (.inr m0)
   unfold D; clear * - h1; omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
  have du:0≤ D∧0≤ u:=by unfold D u; clear * - low tl; omega
  have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
  have fl:(6*(g%4)+r+2*d+y+i-a-2*u)%8=0:=by
   unfold r u; clear * - pp flat ho hθ; omega
  have pm:a+e-i< r+4*(g%4) → (a+e-i-r)%2=0:=by
   have sg:4*(g%4)≤4*g:=by clear * - g0; omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt; clear * - sg lt; omega)
   unfold r; clear * - h; omega
  have nn:2*D-r+3*u+a+2*d-a%2+i-b+2*zd+v-g<0:=by
   unfold r D u; clear * - br gr; omega
  have cap:d≤4∧a≤20∧u=0∧D=0 ∧ -2≤ r∧r≤21:=by
   clear * - ha fee hi hy bs du cu nn dd apr gv bt
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have nd:e=1 → y=0 → g=0∧0< r:=by
   intro ee yy
   have gz:g=0:=by have:=node ee; clear * - this yy; omega
   unfold r; clear * - gz m0; omega
  let s:=g%4
  have sb:0≤ s∧s≤3:=by unfold s; clear * - g; omega
  have adj:2*(s%2)-s≤2*zd+v-g:=by
   unfold s; clear * - pay hz go; omega
  have force : -r+a+2*d-a%2+i+2*(s%2)-s<0:=by
   clear * - nn adj cap bt bs hi; omega
  have nds:e=1 → y=0 → s=0∧0< r:=by
   intro ee yy; unfold s; rw[(nd ee yy).1]; exact ⟨rfl,(nd ee yy).2⟩
  have ev':(r-2*i+2*a)%4=0:=by clear * - ev cap; omega
  have fl':(6*s+r+2*d+y+i-a)%8=0:=by unfold s; clear * - fl cap; omega
  have pm':a+e-i< r+4*s → (a+e-i-r)%2=0:=pm
  have d4:d≤4:=cap.1
  have d0 : -1≤ d:=by clear * - hi dd; omega
  clear * - d0 d4 force nds hi ha hy cu fee dd sb ev' fl' pm'
  clear_value s r
  obtain ⟨s0,s3⟩:=sb
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1200) -ring | interval_cases d<;>first | grind (liaSteps:=1000) -ring | interval_cases s<;>omega
 ·clear * - br hg hm kd ha fee hy hi bs apr heavy sv hθ ho g0
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row47T (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=o+2*g-l-2*a-4*R)
  (lc:T-ψ%2≤ v) (lv:T+ξ-ξ%2-ψ≤ v) :
  0≤3*k-l-2*Z+a+4*d-2*o+9*i+zd:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have cheap:a%2≤ d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have base:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear * - hp ha hi hy q; omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp; omega
 have k2:k%2=0:=by clear * - even; omega
 have lean:3*k-4*Z+a+2*d-y+9*i+zd≤3*k-l-2*Z+a+4*d-2*o+9*i+zd:=by
  clear * - rel ho;omega
 by_contra! bad
 have loss:3*k-4*Z+a+2*d-y+9*i+zd<0:=lean.trans_lt bad
 have mid:3*k-l-2*Z+a-2*y+9*i+zd<0:=by clear * - bad ho;omega
 have high:m+a≤5∨l≤2*m-θ+2*i:=by
  clear * - sq mid base hl kk hi hm hy ha hz
  grind (liaSteps:=2400) -ring
 rcases sq with light|heavy
 ·have small:m≤2∧k+2*i=m∧d≤1:=by
   clear * - loss kk k2 base light hi hy hz dd hm
   grind (liaSteps:=2600) -ring
  clear * - small mid loss kk base light hi hy hz fee dd hm ha g0 hθ ho hq bo pc ft hl even ye flat go
  have le:=small.1
  interval_cases m<;>grind (liaSteps:=6800) (splits:=40) -ring
 have alt:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases pos:0< Z
  ·have:=(pc pos).1
   clear * - this hz; omega
  ·clear * - z0 pos;omega
 have tlo : -m-i≤ T:=by clear * - heavy ft hi; omega
 have zz:Z≤ m+i:=by clear * - heavy base hi hy;omega
 have bound:3*m≤4*d+2*y+4*g ∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear * - this sharp hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear * - up hθ ho; omega
 have small:a≤5∧d≤5∧k+2*i≤ m+2:=by
  clear * - loss kk zz tlo alt bound rl hi hy dd ha hm bs g0 hz fee base heavy
  grind (liaSteps:=5200) -ring
 have tight:k+2*i=m∧m+i-g-2≤ Z:=by
  clear * - loss kk zz tlo alt bound rl hi hy dd ha hm bs g0 hz fee base heavy even small
  grind (liaSteps:=4200) -ring
 have angle:(o+2*zd-l-2*a)%4=0:=by clear * - ye go;omega
 have nt:0< Z:=by
  clear * - loss mid tight even ha hm dd hy hi hz angle rel ho
  grind (liaSteps:=3400) -ring
 rcases alt with z|zr|zt
 ·omega
 ·have m5:m≤5:=by
   clear * - loss zr tight ha hm dd hy hi hz rl small;omega
  clear * - nt zr m5 loss mid high tight small hi hy fee dd ha hm g0 hθ ho hq bo pc ft hl even ye flat go hz pl po base heavy tlo zz bound rl angle
  interval_cases m<;>grind (liaSteps:=3900) (splits:=50) -ring
 have u:4*g+a+2*d-y-i+zd< m:=by clear * - zt loss tight tlo;omega
 have n:m-4*g≤5∧zd≤4:=by
  clear * - u small bound hi hy dd ha hz fee g0 hm
  grind (liaSteps:=2100) -ring
 have cases:m=4*g-2∨m=4*g∨m=4*g+2∨m=4*g+4:=by
  clear * - u n even tight hi hy dd ha hz; omega
 have slack:3*m+a+2*d-y+3*i+zd+4*g+4*T<0:=by
  clear * - loss tight zt; omega
 by_cases near:θ-m<(m+1)/2
 ·have eq:=po near
  have low:m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
   clear * - eq sharp hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  have phase:(2*d+y+2*zd-m-i-a-2*T)%8=0:=by
   clear * - eq flat go ho hθ;omega
  clear * - cases u n slack tlo low hi hy dd ha hz fee even tight phase go nt hm g0
  rcases cases with eq|eq|eq|eq<;>subst m<;>grind (liaSteps:=3400) -ring
 have sm:m≤6:=by
  clear * - near u hi hy ha hz ho hθ dd small
  omega
 clear * - near sm cases u n slack tlo zt loss mid high tight small hi hy fee dd ha hm g0 hθ ho hq bo pc ft hl even ye flat go hz pl base heavy rl angle nt rel
 have hm2 : m % 2 = 0 := by clear * - cases; omega
 have hg2 : g = 0 ∨ g = 1 ∨ g = 2 := by clear * - cases sm g0 u n; omega
 subst heavy
 rcases (show m=0∨m=2∨m=4∨m=6 by clear * - hm sm hm2; omega) with rfl|rfl|rfl|rfl <;>
  rcases hg2 with rfl|rfl|rfl <;>
  first | omega |
   (rcases (show (i=0∧e=0)∨(i=0∧e=1)∨(i=1∧e=1) by clear * - hi; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    (have hk : k = _ := eq_sub_of_add_eq tight.1; subst hk; first | omega | grind (liaSteps:=4500) (splits:=25) -ring))
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s:ℤ}
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
end
section
end
section
theorem tilt41 (p:Rows) (yy:y=j) (gg:G=g) (g0:0≤ g)
  (rel:l≤2*Z-o) (par:l%2=y) (even:(k+2*a)%4=0) (tp:0≤ T+k+3*i)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (node:e=1 → y=(if 0< g then 1 else 0))
  (flat:(R-T)%4=0) (go:(g-zd)%4=0) (H ξ ψ:ℤ) (hn:0≤ H) (hc:H+i≤1)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=θ-l-2*a-4*R)
  (lc:T-ψ%2≤ v) (lv:T+ξ-ξ%2-ψ≤ v) :
  0≤4*k-2*l+a+13*i+zd+2*v:=by
 by_contra bad
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have ho:o=2*d+y:=by have:=p.second_factor; omega
 have hf:=p.factor
 have hθ:=p.wronskian
 have hz:=p.denominator
 have kk:m-2*i≤k:=by clear * - kd; omega
 have x0:2*θ-m≥0:=by omega
 have fake:0<2*m-θ∨k+2*i=0:=by
  clear * - hl even ha hm kk lc tp bad hi hz
  omega
 rcases fake with heavy|shallow
 ·rw[max_eq_right heavy.le] at hl
  have sim:5*(k+2*i-m)+3*(2*m-θ+2*i-l)+(2*θ-m)+2*a+2*zd+4*H+4*(T+k+3*i)<4+2*i :=
   by clear * - lv bad xe ye tp; omega
  have tight:0≤ k+2*i-m∧0≤2*m-θ+2*i-l:=by clear * - kk hl; omega
  have hp:=p.polar
  have hn0:H=0:=by clear * - tight sim x0 ha hz hn tp hc hi; omega
  have lim:k+2*i=m:=by
   clear * - sim x0 ha hz hn tp tight heavy kd even hi
   omega
  have hmz:0< Z → Z ≤ max (-(zd+R)) (-(g+T)):=by intro z; have h:=(p.second_companion z).1; rwa [gg] at h
  have hq:=p.second_wronskian
  have fee:a≤2*o+y+i:=by clear * - hh hf; omega
  have pr:θ-m<(m+1)/2:=by
   clear * - lim sim x0 ha hz hn tp tight heavy kd even hi node go hθ ho hy g0 fee
   grind -ring
  have pr:=hp pr
  have ll:l=2*m-θ+2*i:=by clear * - lim sim x0 ha hz hn tp tight hi par hθ ho; omega
  have eq:2*θ=m∧ψ=0∧ξ%2=1:=by
   clear * - lim ll sim x0 ha hz hn0 tp pr xe ye lv bad hi even
   by_cases it:i=0<;>by_cases aa:a=0<;>omega
  have y1:y=1:=by clear * - eq ho hθ lim xe pr hn0 hy; omega
  have pole:4*g≥y+m+i-a:=by
   have z:max 0 (θ-(m+1)/2-a-e+i)=0:=by clear * - eq ha hi; omega
   rw[z] at sharp
   clear * - sharp gg hq ho pr hθ
   omega
  have corner:i=1∧a=0∧o= -1:=by
   clear * - eq hi pole hθ ha y1 ho fee lim even sim hz hn0 tp tight; omega
  have zcap:zd=0∨zd=1∨zd=2:=by clear * - lim sim x0 ha hz hn tp tight hi; omega
  clear * - corner go flat tp eq sim lim x0 hz hn0 pr hθ ll ha zcap
  rcases zcap with z|z|z<;>omega
 ·have m0:m=0:=by clear * - kk hm shallow; omega
  have shape:l≤2*i∧a+zd≤2:=by
   clear * - hl m0 hu shallow lc tp bad hi hz ha even; omega
  have tl : -i≤ T:=by clear * - shallow tp; omega
  have ro:=p.polar_lower
  have fee:a≤2*o+y+i:=by clear * - hh hf; omega
  have node':i=1 → y=(if 0< g then 1 else 0):=by
   intro ii; exact node (by clear * - ii hi; omega)
  have pz:0< Z → Z ≤ max (-(zd+R)) (-(g+T)):=by intro z; have h:=(p.second_companion z).1; rwa [gg] at h
  clear * - rel pz par hc tl bad shallow lc even hz xe ye shape hθ ho hy m0 ro hu flat go node' fee ha hi lv g0
  by_cases I:i=0<;>by_cases G0:g=0<;>grind -ring
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem uDAE (p:Rows) (yy:y=j) (bs:0≤ b∧b≤ i)
  (even:k%2=0) (tp:0≤ T+k+3*i)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (node:e=1 → y=(if 0< g then 1 else 0))
  (ro : -π₀-1+e≤4*R)
  (charge:R+T-(R+T)%2≤v) :
  0≤6*k+3*a-a%2+20*i-2*b+4*v:=by
 by_contra bad
 have ha:=p.leading
 have hh:=p.middle
 have hm:=p.plane
 have mt:=p.plane_upper
 have hk:=p.determinant
 have hs:=p.site
 have hi:0≤ i∧i≤1:=by clear * - hs; omega
 have rl:=p.polar_lower
 have q:=p.quartic
 have pol : -m-2*i-2*a≤4*R:=by clear * - mt rl hm; omega
 have small:k+(a-a%2)+4*i-2*b<4:=by
  clear * - hk pol charge tp bad; omega
 have simple:0≤ k+2*i∧0≤ a-a%2:=by clear * - ha hk hm; omega
 have bound:m=0 → -a-3*i-1+e≤4*R:=by
  intro z; clear * - ro q z hs hh ha; omega
 have flat:i=0∧k=2∧m=2∧a=1∧R= -1:=by
  clear * - small ha hk hi hm even bs charge tp bad boost bound hs pol simple
  by_cases zero:m=0
  ·have h:=bound zero
   clear * - h zero hs small ha hk even bs charge tp bad boost simple
   rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>by_cases K:k= -2<;>by_cases A:a=0<;>by_cases B:a=1<;>by_cases KK:k=0<;>omega
  ·clear * - zero small ha hk hi hm even bs charge tp bad boost pol simple
   by_cases I:i=0<;>by_cases A:a=0<;>by_cases B:a=1<;>by_cases K:k=0<;>omega
 have th:θ=1:=by clear * - mt rl flat; omega
 have ep:=p.parity37
 have f:=p.factor
 have wk:=p.wronskian
 have hd:=p.second_factor
 have hj:=p.second_source
 clear * - flat th hs ep f wk hd hj yy node hh
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row49R (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4≤ v) :
  0≤3*k-5*Z+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v:=by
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
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have apr:a%2≤ a:=by clear * - ha; omega
 have cheap : -i≤ o:=by clear * - fee hy ho hi ha; omega
 have sv:0≤7*zd+3*v:=by
  clear * - g0 hz go pay
  by_cases small:g+zd≤1<;>omega
 have gv:3*g-6≤7*zd+3*v:=by clear * - go pay hz; omega
 have node:e=1 → (y=0∧g=0)∨(y=1∧0< g):=by
  intro he
  have:=at_node he
  clear * - this g0
  split at this<;>omega
 by_contra! br
 have pos:0< Z:=by clear * - br hm kk ha dd hi bs apr sv; omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z≤π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - h4 aa; omega
  have mini:2*m+3*a+16*d+13*i-8*b+5*y<5+8*(a%2):=by
   clear * - br sv kk c4; omega
  clear * - mini br c4 hm kd ha fee hy hi bs apr even boost sv tiny fac dd hh kk z0
  have guard:i=1 → y=0 → a>0 → False:=by
   intro ii yy aa
   have nd:0≤ d:=by clear * - ii yy aa fee; omega
   have am:a=1∧m≤2:=by
    clear * - nd ii yy aa mini bs hm
    have:a%2≤1:=by omega
    omega
   have kb:k= -2∨2≤ k:=by clear * - even am kk hm ii; omega
   clear * - br c4 ii yy am kb nd sv bs kk
   omega
  clear * - guard br c4 hm kd ha fee hy hi bs apr even boost sv tiny fac dd hh kk z0
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>first | exact guard (by omega) (by omega) (by omega) | omega | grind (liaSteps:=1500) -ring
 have hg0:Z≤ m+i:=by clear * - h4 mm hi hy; omega
 have tl : -m-i≤T:=by clear * - mm ft hi; omega
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   clear * - br h hz rl hg0 hm kd ha fee hy hi bs apr even boost sv dd hh kk z0 fac
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>first | omega | (by_cases one:a=1<;>by_cases mm:m=0<;>omega) | grind (liaSteps:=2000) -ring
  ·clear * - h; omega
 have hg:Z+g≤ m+i:=by clear * - gr tl; omega
 by_cases heavy:θ-m<(m+1)/2
 ·obtain ⟨pp,cut⟩:=hard heavy
  have m0:0< m:=by clear * - hu heavy; omega
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1 → a=0 → 0< D:=by
   intro h a0
   have h1:=boost h a0
   unfold D; clear * - h1; omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
  have du:0≤ D∧0≤ u:=by unfold D u; clear * - low tl; omega
  have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
  have fl:(6*(g%4)+r+2*d+y+i-a-2*u)%8=0:=by
   unfold r u; clear * - pp flat ho hθ; omega
  have pm:a+e-i< r+4*(g%4) → (a+e-i-r)%2=0:=by
   have sg:4*(g%4)≤4*g:=by clear * - g0; omega
   intro lt
   have h:=p.parity37 m0 (by unfold r at lt; clear * - sg lt; omega)
   unfold r; clear * - h; omega
  have nn:3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*zd+3*v-3*g<0:=by
   unfold r D u; clear * - br gr; omega
  have cap:d≤4∧a≤7∧u≤1∧D≤1 ∧ -4≤ r∧r≤6:=by
   clear * - ha fee hi hy bs du cu nn dd apr gv bt
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>first | omega | (by_cases one:a=1<;>by_cases mm:m=0<;>omega) | grind (liaSteps:=2000) -ring
  let s:=g%4
  have sb:0≤ s∧s≤3:=by unfold s; clear * - g; omega
  have adj:7*(s%2)-3*s≤7*zd+3*v-3*g:=by
   unfold s; clear * - pay hz go; omega
  have force:3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*(s%2)-3*s<0:=by
   clear * - nn adj;omega
  have fl':(6*s+r+2*d+y+i-a-2*u)%8=0:=fl
  have pm':a+e-i< r+4*s → (a+e-i-r)%2=0:=pm
  have d4:d≤4:=cap.1
  have d0 : -1≤ d:=by clear * - hi dd; omega
  clear * - d0 d4 force hi ha hy cu fee dd sb ev fl' pm' bt bs du cap
  clear_value s r D u
  obtain ⟨s0,s3⟩:=sb
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1200) -ring | interval_cases d<;>first | grind (liaSteps:=1000) -ring | interval_cases s<;>omega
 ·clear * - br hg hm kd ha fee hy hi bs apr heavy sv hθ ho g0 kk
  grind (liaSteps:=1600) -ring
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
theorem uCNb (ha:0≤a) (fee:a≤4*d+3*y+i) (hi:0 ≤ i∧i≤e∧e≤1)
  (hy:0≤y∧y≤1) (bs:0≤b∧b ≤ i) (boost:b=1 → a=0 → 0< D)
  (cut:r≤a-y-i∨3*r≤4*d+2-2*e)
  (se:0 ≤ s∧s≤3) (du:0≤D∧0≤u) (even:(r+D-2*i+2*a)%4=0)
  (flat:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (pm:a+e-i< r+4*s → (a+e-i-r)%2=0)
  (node:e=1 → y=0 → s=0∧0< r)
  (first:s=1 → 10*D-4*r+14*u+3*a+6*d-a%2-2*b < -2)
  (left:10*D-4*r+14*u+3*a+6*d-a%2-2*b<2*s)
  (right:10*D-4*r+14*u+3*a+6*d-a%2-2*b<2*(4-s)) :
  False:=by
 have top:10*D-4*r+14*u+3*a+6*d-a%2-2*b<4:=by
  clear * - left right; omega
 have blo : -i≤d:=by clear * - ha fee hy hi; omega
 have apr:a%2≤ a:=by clear * - ha; omega
 have snd:y=0 → (i=0∨(s=0∧0< r)):=by
  intro yy
  by_cases h:e=1
  ·exact Or.inr (node h yy)
  ·left; clear * - h hi; omega
 have ss:s=0∨s=1∨s=2∨s=3:=by clear * - se; omega
 clear node
 rcases cut with h|h
 ·have cap:d≤2∧a≤12∧u=0∧D=0 ∧ -3≤ r∧r≤12:=by
   clear * - ha fee hi hy bs du h top blo apr
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have de:d= -1∨d=0∨d=1∨d=2:=by clear * - cap blo hi; omega
  clear pm
  rcases ss with ns|ns|ns|ns<;>by_cases yi:y=0<;>by_cases ii:i=0 <;>
   rcases de with de|de|de|de<;>grind (liaSteps:=980) -ring
 ·have cap:d≤12∧a≤1∧u=0∧D=0 ∧ -3≤ r∧r≤18:=by
   clear * - ha fee hi hy bs du h top blo apr
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have exc:e=0 → a=1 → r=2 → False:=by
   intro ee aa rr
   have q:=pm (by clear * - ee aa rr hi se; omega)
   clear * - q ee aa rr hi; omega
  have de:d= -1∨d=0∨d=1∨d=2∨3≤ d:=by clear * - blo hi; omega
  clear pm
  rcases ss with ns|ns|ns|ns<;>by_cases yi:y=0<;>by_cases ii:i=0 <;>
   by_cases aa:a=0<;>first | grind (liaSteps:=1450) -ring | omega
end
theorem row47R (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4≤ v) :
  0≤10*k-2*l-10*Z+3*a+6*d-2*o-a%2+34*i-2*b+4*zd+2*v+H:=by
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
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have hr:0≤v+2*zd∧g-2≤v+2*zd∧g-g%4≤v+2*zd∧g+g%4-4≤v+2*zd:=by
  clear * - g0 go pay hz
  by_cases q:g%4=3<;>omega
 have apr:a%2≤ a:=by clear * - ha; omega
 have cheap : -i≤ o:=by clear * - fee hy ho hi ha; omega
 by_contra! bad
 have br:10*k-14*Z+3*a+6*d-a%2+34*i-2*b<0:=by
  clear * - bad hn hr rel; omega
 have pos:0< Z:=by
  clear * - br hm kk ha dd hi bs apr even boost fee hy
  by_cases ii:i=0<;>by_cases aa:a=0<;>omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z≤π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 have parity:=p.parity37
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - h4 aa; omega
  clear * - c4 br ha fee hy hi hm kd bs dd low pos even boost
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
   by_cases a1:a=1<;>first | grind (liaSteps:=1700) -ring | omega
 ·have hg0:Z≤ m+i:=by clear * - h4 mm hi hy; omega
  have right:Z+g≤ -T:=by
   rcases le_max_iff.mp h1 with h|h
   ·exfalso
    have sl:Z≤ -R:=by clear * - h hz; omega
    have cap:m≤10∧k+2*i≤12∧o≤10∧a≤20:=by
     clear * - br sl rl low hm hi bs cheap ha fee ho hy apr hg0; omega
    clear * - cap br sl hg0 rl kd hm hi bs cheap ha fee ho hy apr even one boost pos
    by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
     grind (liaSteps:=2600) -ring
   ·clear * - h; omega
  have tl : -m-i≤T:=by clear * - mm ft hi; omega
  have hg:Z+g≤ m+i:=by clear * - right tl; omega
  by_cases heavy:θ-m<(m+1)/2
  ·obtain ⟨pp,cut⟩:=hard heavy
   have m0:0< m:=by clear * - hu heavy; omega
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1 → a=0 → 0< D:=by
    intro h q
    have h1:=boost h q
    unfold D; clear * - h1; omega
   have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
   have se:0≤ s∧s≤3:=by unfold s; clear * - g; omega
   have du:0≤ D∧0≤ u:=by unfold D u; clear * - low tl; omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u; clear * - pp flat ho hθ; omega
   have pm:a+e-i< r+4*s → (a+e-i-r)%2=0:=by
    have sg:4*s≤4*g:=by unfold s; clear * - g0; omega
    intro lt
    have h:=parity m0 (by unfold r at lt; clear * - sg lt; omega)
    unfold r; clear * - h; omega
   have nd:e=1 → y=0 → s=0∧0< r:=by
    intro ee yy
    have z:g=0:=by have:=at_node ee; clear * - this yy g0; split at this<;>omega
    unfold r s; clear * - z m0; omega
   have hfirst:s=1 → g+1≤v+2*zd:=by
    unfold s
    clear * - g0 go pay hz
    intro hs
    by_cases zz:zd≤1<;>omega
   apply uCNb ha fee hi hy bs bt cu se du ev fl pm nd
   ·intro hs
    have hs1:=hfirst hs
    unfold r D u; clear * - bad hn rel hs1 right; omega
   ·unfold r s D u; clear * - bad hn rel hr right; omega
   ·unfold r s D u; clear * - bad hn rel hr right; omega
  ·have r0:(m+1)/2-i≤ a+2*R:=by clear * - pl heavy; omega
   have cap:m≤16∧k+2*i≤18∧a≤8∧g≤6:=by
    clear * - hg low hm bs hi ha hy ho hθ heavy r0 br g0 pos
    by_cases it:i=0<;>by_cases aa:a=0<;>omega
   have yi:i=1 → y=1 → 0< g:=by
    intro ii yt
    have:=at_node (by clear * - hi ii; omega)
    clear * - this yt
    split at this<;>omega
   clear * - yi cap hg right tl hm bs hi ha hy ho hθ heavy r0 br g0 pos flat even one boost fee kd rl
   rcases (show (i=0∧e=0∧b=0)∨(i=0∧e=1∧b=0)∨(i=1∧e=1∧b=0)∨(i=1∧e=1∧b=1) by clear * - hi bs; omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
    rcases (show a=0∨1≤a by clear * - ha; omega) with rfl|ha1 <;>
    grind (liaSteps:=4500) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
theorem uDIY (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (eq:2*U=R-T) (pay:T+U-U%2≤ v) :
  0≤3*k-4*Z+2*a+2*d-4*(a%2)+12*i:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have cheap:a%2≤ d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have base:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear * - hp ha hi hy q; omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp; omega
 have k2:k%2=0:=by clear * - even; omega
 rcases sq with light|heavy
 ·clear * - kk k2 even base light hi hy az cheap fee dd ha hm
  grind (liaSteps:=2400) -ring
 have alt:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases pos:0< Z
  ·have:=(pc pos).1
   clear * - this hz; omega
  ·clear * - z0 pos;omega
 rcases alt with z|zr|zt
 ·clear * - z kk k2 even hi hy fee dd ha hm
  grind (liaSteps:=2400) -ring
 ·have zz:4*Z≤ m+2*i+2*a:=by clear * - zr rl; omega
  clear * - zz hi hy fee dd ha hm kd even
  grind (liaSteps:=3200) -ring
 have tlo : -m-i≤ T:=by clear * - heavy ft hi; omega
 have zz:Z≤ m+i-g:=by clear * - tlo zt; omega
 have bound:3*m≤4*d+2*y+4*g ∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear * - this sharp hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear * - up hθ ho; omega
 by_contra! bad
 have need:4*g+2*a+2*d+2*i+1≤ m+4*(a%2):=by
  clear * - bad kk zz;omega
 have small:a≤4∧d≤5∧k+2*i≤ m+2:=by
  clear * - bad kk zz need bound hi hy dd ha hm g0
  grind (liaSteps:=4000) -ring
 clear * - bad base bound zz need small hi hy fee dd ha hm kd even pe hθ hq ho po pl ft heavy sharp zt g0
 grind (liaSteps:=8500) (splits:=40) -ring
end
section
theorem uBFH (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (eq:2*U=R-T) (pay:T+U-U%2≤ v) :
  0≤21*k-20*Z+6*a+4*d+68*i-4*b+8*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have cheap:a%2≤ d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have base:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear * - hp ha hi hy q; omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp; omega
 have k2:k%2=0:=by clear * - even; omega
 have price:4*R+4*T-8≤8*v:=by clear * - pay eq; omega
 have bt:a=0 → b≤ k+2*i-m:=by clear * - kk boost hi bs; omega
 by_contra! bad
 rcases sq with light|heavy
 ·have mcase:k+2*i=m∧(m=0∨m=2):=by
   clear * - bad kk base ft ro price light fee hi hy bs k2 hm
   omega
  clear * - bad mcase base ft ro price light fee hi hy bs ha eq pay even bt
  obtain ⟨eqm,w|w⟩:=mcase<;>subst m<;>rcases (show i=0∨i=1 by clear * - hi; omega) with rfl|rfl <;>
   grind (liaSteps:=3400) -ring
 have tlo : -m-i≤ T:=by clear * - heavy ft hi; omega
 have zz:Z≤ m+i:=by clear * - heavy base hi hy;omega
 have nz:0< Z:=by
  clear * - bad kk rl price tlo hi hy dd ha hm bs k2 ro heavy bt eq pay even
  grind (liaSteps:=2300) -ring
 have alt:Z≤ -R∨Z≤ -g-T:=by
  have:=(pc nz).1
  clear * - this hz; omega
 have bound:3*m≤4*d+2*y+4*g ∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear * - this sharp hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear * - up hθ ho; omega
 have ru:4*R≥4*d+2*y+4*g-2*m-2*i-2*a∨4*R≥ m-2*i-2*a:=by
  clear * - po pl ho hθ
  by_cases up:θ-m<(m+1)/2<;>omega
 have top:k+2*i=m:=by
  clear * - bad kk rl price tlo zz alt bound ru hi hy dd ha hm bs k2 g0
  grind (liaSteps:=3500) -ring
 have narrow:0≤ a∧a≤6 ∧ -1≤ d∧d≤7:=by
  clear * - bad top rl price tlo zz alt bound ru hi hy dd ha hm bs g0 fee even
  grind (liaSteps:=4400) -ring
 have tight:m+i-1≤ Z ∧ -m-i≤ T∧k%2=0:=by
  clear * - bad top narrow rl price tlo zz alt bound ru hi hy dd ha hm bs g0 fee even
  grind (liaSteps:=2800) -ring
 have gf:0≤ g∧(g≤1∨Z≤ -R):=by
  clear * - tight alt g0;omega
 have ms:m≤14:=by
  clear * - bound narrow tight gf rl fee hi hy hm
  grind (liaSteps:=2600) -ring
 clear * - ms bad top narrow price tlo zz alt bound ru hi hy fee hm bs g0 even pe eq pay bt sharp ho hθ hq po pl base heavy tight gf
 obtain ⟨nm,am,dl,dh⟩:=narrow
 have hm0 : 0 ≤ m := hm
 have hm2 : m % 2 = 0 := by clear * - top tight; omega
 subst heavy
 rcases (show m=0∨m=2∨m=4∨m=6∨m=8∨m=10∨m=12∨m=14 by clear * - hm0 ms hm2; omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rcases (show (i=0∧e=0)∨(i=0∧e=1)∨(i=1∧e=1) by clear * - hi; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   (have hk : k = _ := eq_sub_of_add_eq top; subst hk; grind (liaSteps:=3500) (splits:=30) -ring))
end
section
theorem row47P (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:k%2=0) (pay:R+T-(R+T)%2≤ v) :
  0≤12*k-l-6*Z+4*a-o-a%2+40*i-3*b+4*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have cheap:a%2≤ d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have base:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear * - hp ha hi hy q; omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp; omega
 have k2:=even
 have price:4*R+4*T-4≤4*v:=by clear * - pay; omega
 have bt:a=0 → b≤ k+2*i-m:=by clear * - kk boost hi bs; omega
 by_contra! bad0
 have bad:12*k-8*Z+4*a-a%2+40*i-3*b+4*v<0:=by clear * - bad0 rel;omega
 rcases sq with light|heavy
 ·have mcase:k+2*i=m∧(m=0∨m=2):=by
   clear * - bad kk base ft ro price light fee hi hy bs k2 hm
   omega
  clear * - bad mcase base ft ro price light fee hi hy bs ha pay even bt tp tiny fac pc hz
  obtain ⟨eqm,w|w⟩:=mcase<;>subst m<;>rcases (show i=0∨i=1 by clear * - hi; omega) with rfl|rfl <;>
   grind (liaSteps:=3400) -ring
 have tlo : -m-i≤ T:=by clear * - heavy ft hi; omega
 have zz:Z≤ m+i:=by clear * - heavy base hi hy;omega
 have nz:0< Z:=by
  clear * - bad kk rl price tlo hi hy dd ha hm bs k2 ro heavy bt pay even tp
  grind (liaSteps:=2300) -ring
 have alt:Z≤ -R∨Z≤ -g-T:=by
  have:=(pc nz).1
  clear * - this hz; omega
 have bound:3*m≤4*d+2*y+4*g ∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear * - this sharp hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear * - up hθ ho; omega
 have ru:4*R≥4*d+2*y+4*g-2*m-2*i-2*a∨4*R≥ m-2*i-2*a:=by
  clear * - po pl ho hθ
  by_cases up:θ-m<(m+1)/2<;>omega
 have top:k+2*i=m:=by
  clear * - bad kk rl price tlo zz alt bound ru hi hy dd ha hm bs k2 g0 fee
  grind (liaSteps:=3500) -ring
 have narrow:0≤ a∧a≤5:=by
  clear * - bad top rl price tlo zz alt bound ru hi hy dd ha hm bs g0 fee even
  grind (liaSteps:=4400) -ring
 have gr:4*R≥4*d+4*y-4*g-4*a∨4*R≥2*y-8*g+m-2*a-2:=by
  clear * - bo hθ ho hq
  by_cases h:0<θ-(m+1)/2-a<;>omega
 have tight:m+i-1≤ Z∧m≤10∧k%2=0:=by
  clear * - bad top narrow rl price tlo zz alt bound ru hi hy dd ha hm bs g0 fee even gr
  grind (liaSteps:=3400) -ring
 have gf:0≤ g∧(g≤1∨Z≤ -R):=by
  clear * - tight alt g0 tlo;omega
 clear * - bad top narrow price tlo zz alt bound ru hi hy fee hm bs g0 even pay bt ho hθ hq pl base heavy tight gf gr pc hz tp ro sharp bo
 obtain ⟨nm,am⟩:=narrow
 have hm0 : 0 ≤ m := hm
 have hm' : m ≤ 10 := tight.2.1
 have hm2 : m % 2 = 0 := by clear * - top tight; omega
 rcases (show m=0∨m=2∨m=4∨m=6∨m=8∨m=10 by clear * - hm0 hm' hm2; omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rcases (show i=0∨i=1 by clear * - hi; omega) with rfl|rfl <;> grind (liaSteps:=3500) (splits:=20) -ring)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
section
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row50T (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (go:(g-zd)%4=0)
  (prior:0≤3*k-l-2*Z+a+4*d-2*o+9*i+zd) :
  0≤3*k-l-2*Z+a+6*d-3*o+(a%2)+10*i-2*b+2*zd:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 by_contra! bad
 have special:i=1∧e=1∧b=1∧y=1∧zd=0∧a%2=0∧3*k+a+7=l+2*Z:=by
  clear * - even bad prior ho hi hy hz par bs
  omega
 obtain ⟨i1,e1,b1,y1,zd0,ae,goal⟩:=special
 have high:4≤ g:=by
  have:=at_node e1
  clear * - go y1 zd0 this
  split at this<;>omega
 have kstrong:m-1≤ k:=by
  by_cases mm:0< m
  ·have:=boost b1 (.inr mm)
   clear * - this i1;omega
  clear * - mm kk i1 hm even ae;omega
 have opos : -1≤ o:=by clear * - ho dd i1 y1;omega
 have gap:3*k+a+7+o≤4*Z:=by clear * - goal rel;omega
 have kn:0≤ k:=by clear * - even kstrong hm;omega
 have heavy:π₀=4*m+3:=by
  clear * - gap kstrong tight hp e1 i1 y1 hh hm opos kn
  omega
 have tlo : -m-1≤ T:=by clear * - heavy ft;omega
 have pos:0< Z:=by clear * - gap kstrong hm ha opos;omega
 have alt:=(pc pos).1
 have gm:a+o+4*g≤ m:=by
  clear * - alt zd0 rl i1 tlo gap kstrong hm ha opos high tight heavy y1
  omega
 have low:θ-m<(m+1)/2:=by clear * - hθ gm ha hm high;omega
 have eq:=po low
 clear * - low eq sharp hθ hq ho gm hm ha e1 i1 y1 opos high
 by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row50E (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (eq:2*U=R-T) (pay:T+U-U%2≤ v)
  (je:(o-l+2*zd-2*a)%4=0) (go:(g-zd)%2=0) :
  0≤9*k-l-2*Z+3*a+3*d-2*o-(a%2)+33*i-5*b+zd+8*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp;omega
 have vv : -π₀-1≤4*v:=by
  clear * - ft ro eq hi pay
  by_cases su:U<0<;>omega
 by_contra! neg
 have bad:9*k-4*Z+3*a+d-y-(a%2)+33*i-5*b+zd+8*v<0:=by
  clear * - neg rel ho;omega
 have k2:k%2=0:=by clear * - even;omega
 have od:a%2≤1:=by omega
 have eb:e=0∨e=1:=by clear * - hi;omega
 have ib:i=0∨i=1:=by clear * - hi;omega
 have yb:y=0∨y=1:=by clear * - hy;omega
 by_cases light:π₀≤2*m+a+3*i
 ·have key:m=0∧k= -2*i:=by
   clear * - tight bad light vv kk k2 od bs dd hi hz hm;omega
  have low:4*v≥ -a-3*i∧4*Z≤ a+3*i∧a%2=i:=by
   clear * - light key even vv tight hy hi;omega
  have dn:0≤ d:=by clear * - low fee hy hi ha; omega
  have same:d=0∧zd=0∧y=1∧a+3*i=4*Z∧l=2*Z-o:=by
   clear * - neg low ho key hz bs hy dn rel
   omega
  clear * - neg low fee rel ho key dn hi hz bs ib same ha je
  rcases ib with rfl|rfl<;>omega
 have heavy:=sq.resolve_left light
 have pm:0< m:=by clear * - heavy light ha hi;omega
 have tt : -m-i≤T:=by clear * - heavy ft hi;omega
 have zz:Z≤ m+i:=by clear * - heavy tight hi hy;omega
 have price:4*R+4*T-8≤8*v:=by clear * - eq pay;omega
 have top:k+2*i=m:=by
  clear * - bad kk price zz tt rl az dd hi hy bs hz tight heavy
  by_cases dn:d<0<;>omega
 have eb0:b=0:=by
  clear * - boost bs top hm hi hp heavy ha;omega
 have rem:4*(m+i-Z)+(4*R+m+2*i+2*a)+4*(T+m+i)+a-a%2+d-y+5*i+zd<8:=by
  clear * - top price bad eb0;omega
 have rr4:(4*R+m+2*i+2*a)%4=0:=by clear * - top even;omega
 have two:m≥2:=by clear * - top pm even;omega
 have edge:a=1 → i=0 → y=1 → 0< g:=by
  intro h h0 y1
  have e1:e=1:=by
   by_contra mn
   have:=pe pm (by clear * - two h h0 mn hi;omega)
   clear * - this even top h h0 mn hi;omega
  have:=at_node e1
  clear * - this y1;split at this<;>omega
 have vb : -m-i≤v:=by clear * - heavy vv hi;omega
 have alt:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases pos:0< Z
  ·have:=(pc pos).1
   clear * - this hz; omega
  ·clear * - pos z0;omega
 have nd:0≤ d-y+5*i+zd+a-a%2:=by
  by_contra! low
  have c0:i=0∧y=1∧a≤1∧d=0∧zd=0:=by
   clear * - low az dd hi hy hz od;omega
  have gr0:g≥2:=by
   by_contra! gn
   have gZ:g=0:=by clear * - c0 go g0 gn;omega
   have one1:a=1:=by clear * - c0 two hu hθ ho gZ top even ha;omega
   exact gn.not_ge (by have:=edge one1 c0.1 c0.2.1; clear * - this gZ;omega)
  rcases alt with z|zr|zt
  ·have lm:m=2∧T= -m∧4*R+m+2*a=0:=by
    clear * - z c0 rem rl tt az two;omega
   clear * - lm eq ha c0;omega
  ·have uu:m=2∧a=1:=by
    clear * - c0 zr rl rem az two ha tt top even;omega
   have ne:R≥0:=by clear * - uu c0 pl gr0 hθ ho;omega
   clear * - c0 rem rl zr ne uu tt;omega
  ·have eq0:g=2∧4*R+m+2*a=0∧T= -m:=by
    clear * - c0 zt rl rem gr0 az tt;omega
   have lo:θ=5:=by clear * - hθ ho c0 eq0;omega
   by_cases over:θ-m<(m+1)/2
   ·have:=po over
    clear * - this c0 eq0 lo eq ha;omega
   clear * - over two c0 eq0 lo top even ha eq;omega
 have mid:m+2*i+2*a<4*Z:=by clear * - nd top bad eb0 vb;omega
 have gr:Z+g+T≤0:=by
  have:=(pc (by clear * - ha hm hi mid;omega)).1
  clear * - this mid rl hz; omega
 let w:=4*R+m+2*i+2*a
 have wn:0≤ w:=by unfold w;clear * - rl;omega
 have fb:w+4*(m+i-Z)+4*(T+m+i)+5*i+a-a%2+d-y+zd<8*(U%2):=by
  unfold w
  clear * - bad top eq pay eb0
  omega
 have clean:T= -m-i∧U%2=1∧w≤7∧Z≥ m+i-1∧g≤1:=by
  clear * - fb wn nd gr tt zz g0
  clear_value w
  omega
 obtain ⟨td,eq1,w7,zt,g1⟩:=clean
 have ww:w=0∨w=4:=by clear * - wn w7 rr4;unfold w at *;omega
 have sh:(w+3*m+2*i-2*a)%16=8:=by unfold w; clear * - eq1 eq td;omega
 have pr:(2*m≤ w∧3*m≤4*d+2*y+4*g)∨4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have eq:=po q
   right; clear * - eq hθ ho;omega
  ·left;clear * - q pl ho hθ;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i≤0∨2*y-8*g-w+2*m+2*e-2≤0:=by
  unfold w
  clear * - sharp hq hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left;omega
 have endcost:w+4*(m+i-Z)+5*i+a-a%2+d-y+zd+(2*Z-o-l)<8:=by
  unfold w;clear * - neg eq pay td top eb0 ho;omega
 have mg:g+Z≤ m+i:=by clear * - gr td;omega
 have front:i=1 → y=1 → g>0:=by
  intro u v
  have:=at_node (by clear * - u hi;omega)
  clear * - this v;split at this<;>omega
 clear * - front endcost edge mg zz ww sh pr sx two je go rel ha hz dd od az hi hy fee g0 ho g1
 clear_value w
 rcases ww with rfl|rfl
 ·have eqm:4*d+2*y+4*g=m:=by clear * - pr two;omega
  have gg:g=0∨g=1:=by clear * - g0 g1;omega
  rcases gg with rfl|rfl
  ·have eqf:a=4*d+3*y+i:=by clear * - eqm sx hy two hi fee;omega
   have hd:d≥2:=by clear * - eqf eqm sh hy hi dd;omega
   clear * - hd eqf endcost zz hi hy hz rel od;omega
  ·have sm:i=0∧d≤4∧a≤3:=by
    clear * - endcost go rel mg od az dd hz hi hy;omega
   have alt:a=4*d+3*y∨(y=0∧d=0):=by
    clear * - eqm sm sx fee hi dd hy;omega
   clear * - eqm sm alt sh hy hi dd fee ha;omega
 ·have sm:i=0∧a≤5∧g=0:=by
   clear * - endcost go rel mg zz od az dd hz hi hy g0 front;by_cases gg:g=0<;>omega
  have em:m=2:=by
   clear * - endcost rel zz sm pr sx two hz dd hi hy od
   omega
  have ea:a=1:=by clear * - sh sm em ha;omega
  have ey:y=0:=by clear * - edge sm hy ea;omega
  have d2:2≤ d:=by clear * - em sm pr ey;omega
  clear * - em sm ey ea d2 je go hz ho rel zz endcost;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem row50P (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b ≤ i) (at_node:e=1 → y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤ Ex) (site:e=1 → i=0 → 0< a → 1≤Ex)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:k%2=0) (pay:R+T-(R+T)%2≤ v) :
  0≤6*k+3*a-(a%2)+20*i-2*b+4*v:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp;omega
 rcases sq with light|heavy
 ·have vv : -2*π₀-2≤4*v:=by clear * - ft ro hi pay;omega
  clear * - light vv hm kk ha az hi bs ft ro pay boost
  by_cases mm:1≤ m
  ·omega
  by_cases aa:2≤ a
  ·omega
  interval_cases a<;>rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have tt : -m-i≤T:=by clear * - heavy ft hi;omega
 have vv : -5*m-6*i-2*a-4≤4*v:=by clear * - tt rl pay;omega
 by_contra! neg
 have cut:m≤3:=by clear * - vv neg kk bs ha az;omega
 have par2:m=0∨m=2:=by clear * - vv neg kd bs ha az cut hm; omega
 obtain mm|mm:=par2
 ·have aa:a=0:=by clear * - hp heavy mm hi ha; omega
  clear * - tt pay aa mm rl hi kk bs neg boost
  rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have key:a=1∧i=0∧R= -1:=by
  clear * - tt pay mm rl hi kk bs neg ha boost
  rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have st:θ=1:=by clear * - pl hu key mm;omega
 clear * - bo key st hθ hq g0 ho hy mm fee
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end
end
section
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
 have H0:0≤ w:=by unfold w;clear * - h;omega
 have cd:0≤ D:=by unfold D;clear * - kd;omega
 have hb:b=1→(a=0∨0< m)→1≤ D:=by unfold D;clear * - boost;omega
 have pd: -i≤ d:=by clear * - fee hi hy ha;omega
 have apt:a%2≤ a:=by clear * - ha;omega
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
   have bt:b=1:=by clear * - q cd bs hi;omega
   have mt:m=0:=by clear * - q cd bs hi hm hb bt;omega
   unfold D at q cd ⊢
   clear * - q cd bs hi mt hc hn;omega
 rcases no with ⟨neg,b1,d0,i1,m0,k2,h0⟩|ok
 ·have cr: -a-3≤4*R:=by have v:=root0 m0;clear * - v i1 hi;omega
  have ban:3≤ a:=by
   clear * - ha i1 m0 k2 even one b1 pos hz h;omega
  have mini:3+a+6*d-4*y-4*(a%2)+30*w+32*zd<24:=by
   unfold w;clear * - cr br m0 k2 i1 b1 h0;omega
  have small:a≤13∧zd=0∧R= -Z:=by
   unfold w at mini H0
   clear * - mini ban hz H0 hy fee i1;omega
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
    clear * - forced eq tilt go ho;omega
   ·clear * - c data hi ha hy fee hn even rl br h pos rate hz
    grind (liaSteps:=1000) -ring
  ·have d0:b=D∧w=0∧zd=0∧a≤5:=by
    clear * - lo hm ok H0 hz ha fee pd hi hy hn apt
    grind (liaSteps:=500) -ring
   have ze:Z= -R∧zd=0∧k=b-2*i+m:=by
    unfold D w at d0;clear * - d0;omega
   have bound:m≤3:=by
    clear * - ze br rl h ha fee hy hn apt hi hz d0;omega
   have tight:2*o+2*Z-2*a=8*((o+Z-a)/4):=by
    clear * - ze tilt ho eq go;omega
   obtain ⟨_,_,_,small⟩:=d0
   clear * - bound small ze hm hi ha hy fee bs hn hc even kd root0 rl br angle ho pos tight
   by_cases mm:m=0
   ·by_cases it:i=0<;>grind (liaSteps:=900) -ring
   by_cases it:i=0
   ·grind (liaSteps:=900) -ring
   clear * - bound small ze hm hi ha hy fee bs hn even kd rl br pos mm it
   have mi:m=1:=by grind (liaSteps:=800) -ring
   have a4:a=0∨a=2∨a=4:=by clear * - small ze mi it hi bs kd even ha;omega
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
 have blo : -i≤ d:=by clear * - ha fee hy hi; omega
 have ss:s=0∨s=1∨s=2∨s=3:=by clear * - se; omega
 have apr:a%2≤ a:=by clear * - ha; omega
 have db:b≤ D:=by clear * - hi du bs boost; omega
 rcases cut with h|h
 ·have cap:d≤1∧a≤8∧u=0∧D=b ∧ -2≤ r∧r≤8:=by
   clear * - ha fee hi hy bs du h loss blo apr se hH db; omega
  clear * - cap h loss hi hy bs fee ha se hH even flat pm node angle ss blo
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1400) -ring | interval_cases d<;>grind (liaSteps:=1900) -ring
 ·have cap:a≤1∧D=b∧u=0 ∧ -2≤4*d-3*r∧4*d-3*r≤2:=by
   clear * - ha hi hy bs du h loss apr se db hH; omega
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
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have apr:a%2≤ a:=by clear * - ha; omega
 have cheap : -i≤ o:=by clear * - fee hy ho hi ha; omega
 by_contra! bad
 have br:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0:=by
  clear * - bad rel ho; omega
 have gv:g%4≤ zd:=by clear * - go hz; omega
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
 have h4:4*Z≤π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 have root0 (mm:m=0) : -a-3*i-1+e≤4*R:=by
  clear * - ro hp mm hi hh ha; omega
 have parity:=p.parity37
 have eq:=pole pos
 have right:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   have rate:4*Z≤2*m+a+3*i+1-y∨Z≤ m+i:=by clear * - cc h4 hi hy; omega
   exact uCa6 hm hi ha hy fee bs hz hn hc even kd root0 rl one boost br angle tilt go ho eq h pos rate
  ·clear * - h; omega
 have small:m=0 → -i≤ T → False:=by
  intro m0 tl
  have hot:i=1∧e=1∧Z=1∧g=0∧y=0∧T= -1:=by
   clear * - right m0 tl hi g0 yi pos; by_cases eq:i=1<;>omega
  clear * - hot br low bs ha fee one even flat boost rl hn hz m0
  grind (liaSteps:=1100) -ring
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=by clear * - h4 aa; omega
  have full:4*m+4*i-e≤2*m+a+3*i:=by clear * - aa hp; omega
  have cap:m=0∧k= -2∧i=1:=by
   have weak:48*(k+2*i-m-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0:=by
    clear * - br c4 rl; omega
   have m0:m=0:=by
    by_contra mn
    have db:b≤ k+2*i-m:=by clear * - boost mn hm hi bs low; grind -ring
    clear * - weak db mn hm hi bs fee full kd hy hz hn ha
    grind (liaSteps:=700) -ring
   have lowr:=root0 m0
   have w:48*k+2*a+12*d+7*y-18+3*e+102*i-48*b-8*(a%2)<0:=by
    clear * - lowr c4 br m0 hz hn; omega
   have kc:k≤0:=by clear * - w hi bs fee hy ha; omega
   have ke:k=0∨k= -2∧i=1:=by clear * - kc hi even kd m0; omega
   rcases ke with ke|ke
   ·have ae:a%2=0:=by clear * - ke even; omega
    have i0:i=0:=by clear * - ke ae w hi bs fee hy ha; omega
    have ad:4≤ a∧1≤ d:=by clear * - i0 m0 ae pos c4 fee hy; omega
    clear * - i0 ad w ke ae hi bs hy; omega
   ·exact ⟨m0,ke⟩
  exact small cap.1 (by clear * - tp cap; omega)
 ·have hg0:Z≤ m+i:=by clear * - h4 mm hi hy; omega
  have tl : -m-i≤T:=by clear * - mm ft hi; omega
  have hg:Z+g≤ m+i:=by clear * - right tl; omega
  by_cases heavy:θ-m<(m+1)/2
  ·obtain ⟨pp,cut⟩:=hard heavy
   have m0:0< m:=by clear * - hu heavy; omega
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1 → 0< D:=by
    intro h
    have h1:=boost h (.inr m0)
    unfold D; clear * - h1; omega
   have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - cut; omega
   have se:0≤ s∧s≤3:=by unfold s; clear * - g; omega
   have du:0≤ D∧0≤ u:=by unfold D u; clear * - low tl; omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u; clear * - pp flat ho hθ; omega
   have pm:a+e-i< r+4*s → (a+e-i-r)%2=0:=by
    have sg:4*s≤4*g:=by unfold s; clear * - g0; omega
    intro lt
    have h:=parity m0 (by unfold r at lt; clear * - sg lt; omega)
    unfold r; clear * - h; omega
   have nd:e=1 → y=0 → s=0∧0< r:=by
    intro ee yy
    have z:g=0:=by have:=at_node ee; clear * - this yy g0; split at this<;>omega
    unfold r s; clear * - z m0; omega
   have an:(3*r+D+4*H-4*d-2*y)%8=0:=by
    unfold r D; clear * - pp angle hθ ho; omega
   apply uCNc ha fee hi hy bs bt cu se du ev fl pm nd ⟨hn,hc⟩ an
   unfold r s D u; clear * - br gv right pp ho hθ; omega
  ·have r0:(m+1)/2-i≤ a+2*R:=by clear * - pl heavy; omega
   have m0:0< m:=by
    by_contra! z
    exact small (by clear * - z hm; omega) (by clear * - z tl; omega)
   have np:b≤ k+2*i-m:=by clear * - boost hi bs m0 low; by_cases bb:b=1<;>omega
   have nn:24*g+7*a-7*y-4*(a%2)-3*i-24*b+2*zd+24*(k+2*i-m)+2*H<0:=by
    clear * - hg hθ ho heavy r0 br; omega
   have cap:g=0∧a≤1∧k+2*i-m=b∧Z=m+i∧T= -m-i:=by
    clear * - nn hg right tl hm hi ha hy ho hθ heavy r0 br g0 pos np hn hz
    omega
   have par:(y+m+i-a)%2=0:=by
    clear * - cap ho flat tilt eq; omega
   have forced:y=1∧a=1∧e=0∧i=0∧b=0∧m%2=0:=by
    have pm:=parity m0
    clear * - nn cap hi hy ha bs even par yi hz hn m0 pm
    grind (liaSteps:=700) -ring
   have contr:=parity m0 (by clear * - forced m0; omega)
   clear * - forced contr; omega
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
 have mz:m=0∧k= -2*i:=by clear * - cap kk hi hm even; omega
 have ev:(a+3*i)%2=0:=by clear * - even mz;omega
 have b1:4*Z≤ a+3*i:=by clear * - light ev mz hy;omega
 have aa:a%2=i:=by clear * - ev hi;omega
 have tt:(a+3*i)%4=0:=by
  clear * - ba hi fee hy b1 mz aa hn
  by_contra nx
  have:=show 4*Z+1≤ a+3*i by omega
  omega
 have hh:a≤4*d+i:=by clear * - fee hy tt;omega
 clear * - ba b1 aa hh hn mz;omega
private theorem uCXG (ha:0≤ a) (fee:a≤4*d+3*y+i) (hi:0≤ i∧i≤ e∧e≤1)
  (hy:0≤ y∧y≤1) (hm:0≤ m) (hn:0≤ H)
  (kk:m-2*i≤ k) (even:(k+2*a)%4=0)
  (z:Z≤ m+i) (zr:Z≤ -R) (rl : -m-2*i-2*a≤4*R)
  (angle:(k+4*H-2*a-4*R)%8=0)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have cap:4*d-3*(a%2)+3*i+9*(k+2*i-m)+3*H<0:=by clear * - z zr rl ba;omega
 have dn:0≤ d:=by
  by_contra! h
  have:a=0∧i=1:=by clear * - ha fee hy hi h;omega
  clear * - this fee hm kk hn hy ba zr rl;omega
 have eq:d=0∧a%2=1∧i=0∧H=0∧k=m:=by clear * - cap kk hi hn dn;omega
 have km:m=2∧a=3:=by clear * - eq kk even ba fee hy hm ha zr rl;omega
 clear * - eq km angle ba zr rl;omega
private theorem uD0J (ha:0≤ a) (fee:a≤4*d+3*y+i) (hi:0≤ i∧i≤ e∧e≤1)
  (hy:0≤ y∧y≤1) (hm:0≤ m) (hn:0≤ H)
  (kk:m-2*i≤ k) (even:(k+2*a)%4=0)
  (pe:0< m → a+e-i< m → (a+e-i-m)%2=0)
  (angle:(k+4*H-2*a-4*R)%8=0)
  (hg:Z+g≤ m+i)
  (cut:((m-4*g≤ a-y-i)∧2*R=2*d+y+2*g-m-i-a)∨3*(m-4*g)≤4*d+2-2*e)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have nn:9*(k+2*i-m)-3*(m-4*g)+2*a+4*d-3*(a%2)+i+3*H<0:=by clear * - ba hg;omega
 rcases cut with ⟨le,eq⟩|le
 ·have eq1:i=0∧a%2=1∧H=0∧k=m∧m-4*g=a-y :=
   by clear * - le nn kk hi fee hn;omega
  have eq2:y=1∧a=4*d+3:=by clear * - le nn eq1 even fee hy;omega
  clear * - angle eq1 eq2 eq;omega
 ·have eq1:i=0∧H=0∧k=m∧a=1∧e=0∧3*(m-4*g)=4*d+2:=by
   clear * - le nn kk hi ha hn even
   have low:k=m-2*i∧H=0∧a≤1:=by omega
   by_cases z:a=0<;>by_cases q:i=0<;>omega
  have mm:2≤ m:=by clear * - hm eq1 even;omega
  have:=pe (by omega) (by omega)
  clear * - this eq1 even;omega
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;clear * - this;omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have cheap:a%2≤ d+y+i:=by clear * - fee ha hi hy; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 by_contra! bad
 have ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0:=by
  clear * - bad rel; omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp; omega
 rcases sq with light|heavy
 ·exact low49F fee hi hy hm hn kk even (by clear * - tight light;omega) ba
 have tt : -m-i≤T:=by clear * - ft heavy hi;omega
 have hz0:Z≤ m+i:=by clear * - tight heavy hi hy;omega
 have pos:0< Z:=by
  clear * - ba kk ha hm hi hn fee hy dd even
  by_cases ii:i=0<;>by_cases aa:a=1<;>omega
 have hg:Z+g≤ m+i:=by
  rcases le_max_iff.mp (pc pos).1 with h|h
  ·exact (uCXG ha fee hi hy hm hn kk even hz0 (by clear * - h hz;omega) rl angle ba).elim
  ·clear * - h tt; omega
 apply uD0J ha fee hi hy hm hn kk even pe angle hg _ ba
 by_cases q:θ-m<(m+1)/2
 ·have eq:=po q
  clear * - sharp hq hθ ho eq
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -i≤ d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤ k:=by clear * - kd; omega
 have az:a%2≤ a:=by clear * - ha; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have tight:4*Z≤π₀+1-y:=by
  by_cases hz:0< Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 by_contra! neg
 have bad:17*k-22*Z+5*a+6*d-2*y-3*(a%2)+56*i-8*b+zd+2*R+4*H<0:=by
  clear * - neg rel ho;omega
 have pos:0< Z:=by
  by_contra! z1
  have low:k=m∧m=0∧i=0∧d=0∧a=0∧R=0∧zd≤1∧y=1:=by
   clear * - z1 z0 bad rl kk bs hy hi hz hn ha az fee hm even;omega
  clear * - z1 z0 low go tilt ho neg rel bs hz hn
  omega
 have lz:=pole pos
 have owe:8*k-10*Z+3*a+2*d-2*y+25*i-8*b+zd+2*R+H<0:=by
  clear * - neg prior ho;omega
 have od:a%2≤1:=by omega
 have step:m+b≤k+2*i∨m=0:=by clear * - hm hi bs boost kk;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp;omega
 by_cases light:π₀≤2*m+a+3*i
 ·have mz:m=0∧k= -2*i:=by
   have cap:34*(k-m+2*i)+10*m+4*d+6*i-16*b+y+e<18:=by
    clear * - bad ro tight light fee hz hn od;omega
   clear * - cap kk step hm bs hi hy dd even;omega
  have ev:a%2=i∧(a+3*i)%2=0:=by clear * - even mz hi;omega
  have exactz:4*Z=a+3*i:=by
   have ce:4*Z≤ a+3*i:=by clear * - light tight mz hy ev;omega
   by_contra ne
   have tiny:4*Z+2≤ a+3*i:=by clear * - ne ce ev;omega
   have dn:d≥0:=by clear * - pos tiny fee hi hy;omega
   clear * - tiny dn bad ro light mz ev hz hn bs hi hy fee;omega
  have rl0 : -Z≤ R ∧ -Z≤ T:=by clear * - exactz light mz ro ft hi;omega
  have dd0:Z≤ d+i:=by clear * - exactz fee hy;omega
  have il:i=1∧H=0:=by
   clear * - exactz pos dd0 mz ev rl0 bad hz hn hi bs hy hc;omega
  have cp:g%4=0∧(R+Z)%4=0:=by
   have:=(pc pos).1
   clear * - this flat go rl0 g0 hz;omega
  have congr:Z%2=1∧y=0∧(2*d+Z+3)%4=0:=by
   clear * - exactz il mz cp tilt angle hy ho lz;omega
  have b1:b=1:=by clear * - congr bad il mz ev exactz dd0 rl0 cp hz pos bs;omega
  have rr:R= -Z∧d≤3:=by
   clear * - congr bad il mz ev exactz dd0 rl0 cp hz pos b1;omega
  have dn:0≤ d:=by clear * - dd0 il pos;omega
  clear * - rr congr il mz ev exactz dd0 pos bad hz old ho lz b1 dn
  have du:=rr.2
  interval_cases d<;>omega
 have heavy:=sq.resolve_left light
 have tt : -m-i≤T:=by clear * - heavy ft hi;omega
 have zz:Z≤ m+i:=by clear * - heavy tight hi hy;omega
 have pm:0< m:=by clear * - light heavy hm hi ha;omega
 have sk:=step.resolve_right (ne_of_gt pm)
 have hg:Z+g≤ m+i:=by
  rcases le_max_iff.mp (pc pos).1 with r|r
  ·have br:m+28*(m+i-Z)+6*i+18*b+34*(k-m+2*i-b)+5*(4*R+m+2*i+2*a)+
      12*d+18*zd+8*H<10:=by
    clear * - bad r od hy;omega
   have n:0≤ d:=by
    by_contra! h
    have a0:a=0:=by clear * - fee ha h hi hy;omega
    clear * - a0 br zz sk dd hz hn rl hi bs pm r pos h
    omega
   have fix:d=0∧Z=m+i∧H=0∧k=m-2*i∧zd=0∧4*R+m+2*i+2*a≤1∧a≤3+i:=by
    clear * - br zz sk hz hn rl hi bs pm n fee hy even
    omega
   have eq:m=2∧R= -m-i∧a=3+i:=by
    clear * - fix r pm rl even hi;omega
   clear * - eq fix angle;omega
  ·clear * - r tt;omega
 let w:=4*R+m+2*i+2*a
 have wn:0≤ w:=by unfold w;clear * - rl;omega
 have pr:(2*m≤ w∧3*m≤4*d+2*y+4*g)∨4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have eq:=po q
   right; clear * - eq hθ ho;omega
  ·left;clear * - q pl ho hθ;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i≤0∨2*y-8*g-w+2*m+2*e-2≤0:=by
  unfold w
  clear * - sharp hq hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left;omega
 have old2:0≤12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H:=by
  clear * - lz old ho;omega
 have pr2:0≤9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H:=by
  clear * - lz prior;omega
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
   have:=at_node (by clear * - x hi;omega)
   clear * - this y1 eq;split at this<;>omega
  have am:a=1∧m≥2∧m%2=0:=by
   clear * - eq e0 tilt even ho lz y1 pm ha;omega
  have:=pe pm (by clear * - e0 am;omega)
  clear * - this am e0;omega
 rcases sx with small|large
 ·have mg:m-4*g≤ a-y-i:=by clear * - small eqm;omega
  have lo:y=1∧a=4*d+3+i∧k=m-2*i+b∧Z=m+i-g∧m-4*g=a-y-i∧H=0:=by
   unfold w at eqm
   clear * - owe eqm mg sk hg fee hz hn hy
   omega
  have sharp0:0≤3*i+9*b-3*(a%2)∧3*i+9*b-3*(a%2)<1:=by
   unfold w at eqm
   clear * - lo eqm pr2 bad hz
   omega
  clear * - lo sharp0 bs hi;omega
 ·have ea:a≤1:=by
   clear * - cap eqm large hg sk ha g0 bs hi hy od
   omega
  clear * - ea gap eqm hy ha;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem uAly (p:Rows) (bs:0≤ b∧b≤ i)
  (g0:0≤ g) (gg:g=G) (yy:y=j)
  (at_node:e=1 → y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤ Z)
  (boost:b=1 → a=0 → m+1≤ k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k)
  (ke:k%2=0) (v:ℤ) (prod:(R+T)%2=0) (gd:g-zd-(g-zd)%2≤v) :
  0≤k-2*Z+a+2*d-a%2+6*i-2*b+4*zd+2*v:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+i+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  have lead:=p.leading_odd
  clear * - hq lead pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)≤θ-(m+1)/2-a+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear * - pos; omega
   rw[c] at lead
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have ft:=p.fourth
 have hp:=p.quartic
 have lower:4*Z≤π₀+1-y:=by
  by_cases z:0< Z
  ·have hz:=p.denominator
   obtain ⟨_,ll⟩:=p.second_companion z
   clear * - ll ft hz hy; omega
  ·clear * - z hp ha hi hy; omega
 have cc:π₀=a+3*i∨π₀=4*m+4*i-e∨π₀=2*m+a+2*i-h:=by clear * - hp; omega
 have weak:0≤4*zd+2*v:=by
  have hz:=p.denominator
  clear * - gd g0 hz
  omega
 rcases cc with eq|eq|eq
 ·rw[eq] at lower
  clear * - lower hi hy ha fee hm kk bs weak
  omega
 ·have he:i≤ e∧e≤1:=by have:=p.site; omega
  have tl : -m-i≤T:=by clear * - eq he hi ft; omega
  by_cases pos:0< Z
  ·have hz:=p.denominator
   obtain ⟨u,_⟩:=p.second_companion pos
   have cases:Z≤-R∨Z≤-g-T:=by clear * - hz u; omega
   rcases cases with hr|hg
   ·clear * - hr hm hi hy ha fee dd rl kk bs weak
    omega
   ·have gL:2*g-2≤4*zd+2*v:=by clear * - gd hz; omega
    have zy:Z ≤ m+i-g:=by clear * - hg tl; omega
    by_cases heavy:θ-m<(m+1)/2
    ·obtain ⟨pp,f⟩:=hard heavy
     by_contra bad
     have cost:2*d+2*(i-b)+2*(T+m+i)+2*(zd+1-(g-zd)%2)+
       (a-a%2)+(k+2*i-m)+(4*g-m)≤0:=by
      clear * - gd hg bad ke
      omega
     have af:a%2≤a:=by clear * - ha; omega
     have oi:a%2≤o+i:=by
      clear * - ho fee ha hi hy
      by_cases w:a=0<;>omega
     have odd:g%2=1∧m%2=0∧T=-m-i∧b=i∧k+2*i=m:=by
      have close:T+m+i=0∧zd+1-(g-zd)%2=0∧i-b=0∧k+2*i-m=0:=by
       clear * - cost oi ho tl bs kk f af dd hi hy hz
       rcases f with f|f<;>omega
      clear * - close hz ke; omega
     obtain ⟨odd,mm,te,bi,km⟩:=odd
     have pos:a=0 → i=0:=by clear * - bi km boost hi; omega
     have tight:2*d+(a-a%2)+(4*g-m)≤0:=by
      clear * - cost km te bi hz
      omega
     clear * - tight pp f odd mm te pos fee prod hi hy ha ho hθ oi dd af
     rcases f with f|f
     ·have sat:o+i=a%2∧4*g-m=y+i-a:=by
       clear * - f tight oi ho; omega
      have oy:o=y:=by clear * - sat ho hi hy fee pos ha; omega
      clear * - sat oy pp hθ odd mm te prod
      omega
     ·have sat:4*g-m = -2*d∧a=a%2:=by
       clear * - tight f dd hi af mm; omega
      have oy:y+i=a:=by
       clear * - sat pp ho hθ mm hy hi pos; omega
      clear * - sat oy pp ho hθ odd mm te prod
      omega
    ·clear * - heavy zy gL weak kd fee ho hθ g0 bs ha hi hy
     omega
  ·clear * - pos hm hi ha kk bs weak dd
   omega
 ·rw[eq] at lower
  clear * - lower hi hy ha fee fac kk ke bs weak
  omega
theorem rowQuotient (p:Rows) (bs:0≤ b∧b≤ i)
  (g0:0≤ g) (gg:g=G) (yy:y=j)
  (at_node:e=1 → y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤ Z)
  (boost:b=1 → a=0 → m+1≤ k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k)
  (ke:k%2=0) (v:ℤ) (prod:(R+T)%2=0) (gd:g-zd-(g-zd)%2≤v) :
  0≤8*k-12*Z+3*a+6*d+o-2*(a%2)+31*i-4*b+8*zd+4*v:=by
 have sharp:=uAly p bs g0 gg yy at_node rel par z0 boost tiny ke v prod gd
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+i+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  have lead:=p.leading_odd
  clear * - hq lead pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)≤θ-(m+1)/2-a+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear * - pos; omega
   rw[c] at lead
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have ft:=p.fourth
 have hp:=p.quartic
 have lower:4*Z≤π₀+1-y:=by
  by_cases z:0< Z
  ·have hz:=p.denominator
   obtain ⟨_,ll⟩:=p.second_companion z
   clear * - ll ft hz hy; omega
  ·clear * - z hp ha hi hy; omega
 have cc:π₀=a+3*i∨π₀=4*m+4*i-e∨π₀=2*m+a+2*i-h:=by clear * - hp; omega
 have weak:0≤4*zd+2*v:=by
  have hz:=p.denominator
  clear * - gd g0 hz
  omega
 rcases cc with eq|eq|eq
 ·rw[eq] at lower
  clear * - lower hi hy ha fee hm kk bs weak ho ke boost
  omega
 ·have he:i≤ e∧e≤1:=by have:=p.site; omega
  have tl : -m-i≤T:=by clear * - eq he hi ft; omega
  by_cases pos:0< Z
  ·have hz:=p.denominator
   obtain ⟨u,_⟩:=p.second_companion pos
   have cases:Z≤-R∨Z≤-g-T:=by clear * - hz u; omega
   rcases cases with hr|hg
   ·have zm:Z≤ m+i:=by clear * - lower eq he hi hy; omega
    clear * - hr zm hm hi hy ha fee dd rl kk bs weak ho ke boost
    by_cases dp:0< d
    ·omega
    by_cases dn:d<0
    ·by_cases b1:b=1
     ·have a0:a=0:=by omega
      have b':=boost b1 a0
      omega
     ·omega
    by_cases y0:y=0<;>omega
   ·have gL:2*g-2≤4*zd+2*v:=by clear * - gd hz; omega
    have zy:Z ≤ m+i-g:=by clear * - hg tl; omega
    by_cases knot:k= -2
    ·have fast:i=1∧m=0∧g=0∧Z=1:=by clear * - knot kk hi hm zy g0 pos; omega
     have nonneg:0≤ d:=by clear * - fast hu hθ ho hy; omega
     clear * - fast nonneg boost knot weak ho hy ha bs
     by_cases b1:b=1
     ·have ap:0< a:=by omega
      omega
     ·omega
    suffices bound:0≤6*k-8*Z+a+4*d+y+19*i by
     linarith only[sharp,bound,ho]
    by_cases heavy:θ-m<(m+1)/2
    ·obtain ⟨pp,f⟩:=hard heavy
     clear * - pp f ke ho fee hθ ha hi hy kk zy
     rcases f with f|f
     ·omega
     have cap : -1≤6*k-8*Z+a+4*d+y+19*i:=by
      clear * - f fee ha hi kk zy
      omega
     by_cases km:k=m-2*i
     ·have odd:(a+y+i)%2=0:=by clear * - pp km hθ ho ke; omega
      clear * - odd cap
      omega
     ·omega
    ·clear * - heavy zy kk fee ho hθ g0 ha hi hy ke hm pos knot
     by_cases i0:i=0<;>omega
  ·clear * - pos hm hi ha kk bs weak dd ho hy boost ke fee
   omega
 ·rw[eq] at lower
  clear * - lower hi hy ha fee fac kk ke bs weak ho boost hm
  omega
set_option maxHeartbeats 6500000 in
theorem uBkI (p:Rows) (bs:0≤b∧b ≤ i)
  (g0:0≤g) (gg:g=G) (yy:y=j)
  (at_node:e=1 → y=(if 0<g then 1 else 0)∧j=(if 0<G then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
  (ke:k%2=0) (v:ℤ) (prod:(R+T)%2=0) (gd:g-zd-(g-zd)%2  ≤  v) :
  0≤37*k-6*l-38*Z+7*a+14*d-a%2+124*i-4*b+4*zd+2*v:=by
 have sharp:=uAly p bs g0 gg yy at_node rel par z0 boost tiny ke v prod gd
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤y∧y≤1:=by have:=p.source; omega
 have hi:0 ≤ i∧i≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+i+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  have lead:=p.leading_odd
  clear * - hq lead pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)  ≤  θ-(m+1)/2-a+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear * - pos; omega
   rw[c] at lead
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a  ≤  4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i  ≤  2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i  ≤  k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a  ≤  4*R:=by clear * - pl hu hm; omega
 have ft:=p.fourth
 have hp:=p.quartic
 have lower:4*Z  ≤  π₀+1-y:=by
  by_cases z:0< Z
  ·have hz:=p.denominator
   obtain ⟨_,ll⟩:=p.second_companion z
   clear * - ll ft hz hy; omega
  ·clear * - z hp ha hi hy; omega
 have cc:π₀=a+3*i∨π₀=4*m+4*i-e∨π₀=2*m+a+2*i-h:=by clear * - hp; omega
 have weak:0≤4*zd+2*v:=by
  have hz:=p.denominator
  clear * - gd g0 hz
  omega
 rcases cc with eq|eq|eq
 ·rw[eq] at lower
  clear * - lower hi hy ha fee hm kk bs weak ho ke boost rel tiny fac
  by_cases ix:i=0<;>by_cases yy:y=0<;>omega
 ·have he:i≤e∧e≤1:=by have:=p.site; omega
  have tl : -m-i  ≤  T:=by clear * - eq he hi ft; omega
  by_cases pos:0< Z
  ·have hz:=p.denominator
   obtain ⟨u,_⟩:=p.second_companion pos
   have cases:Z ≤ -R∨Z ≤ -g-T:=by clear * - hz u; omega
   rcases cases with hr|hg
   ·have zm:Z ≤ m+i:=by clear * - lower eq he hi hy; omega
    clear * - hr zm hm hi hy ha fee dd rl kk bs weak ho ke boost rel
    by_cases dp:0< d
    ·omega
    by_cases dn:d<0
    ·by_cases b1:b=1
     ·have a0:a=0:=by omega
      have b':=boost b1 a0
      omega
     ·omega
    by_cases y0:y=0<;>omega
   ·have gL:2*g-2  ≤  4*zd+2*v:=by clear * - gd hz; omega
    have zy:Z  ≤  m+i-g:=by clear * - hg tl; omega
    by_cases knot:k= -2
    ·have fast:i=1∧m=0∧g=0∧Z=1:=by clear * - knot kk hi hm zy g0 pos; omega
     have nonneg:0≤d:=by clear * - fast hu hθ ho hy; omega
     clear * - fast nonneg boost knot weak ho hy ha bs rel
     by_cases b1:b=1
     ·have ap:0< a:=by omega
      omega
     ·omega
    suffices bound:0≤6*k-8*Z+a+4*d+y+19*i by
     linarith only[sharp,bound,ho,rel,bs.1,bs.2]
    by_cases heavy:θ-m<(m+1)/2
    ·obtain ⟨pp,f⟩:=hard heavy
     clear * - pp f ke ho fee hθ ha hi hy kk zy
     rcases f with f|f
     ·omega
     have cap : -1≤6*k-8*Z+a+4*d+y+19*i:=by
      clear * - f fee ha hi kk zy
      omega
     by_cases km:k=m-2*i
     ·have odd:(a+y+i)%2=0:=by clear * - pp km hθ ho ke; omega
      clear * - odd cap
      omega
     ·omega
    ·clear * - heavy zy kk fee ho hθ g0 ha hi hy ke hm pos knot
     by_cases i0:i=0<;>omega
  ·clear * - pos hm hi ha kk bs weak dd ho hy boost ke fee rel
   omega
 ·rw[eq] at lower
  clear * - lower hi hy ha fee fac kk ke bs weak ho boost hm rel
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end
section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
set_option maxHeartbeats 6500000 in
theorem uBkH (p:Rows) (bs:0  ≤  b∧b  ≤  i)
  (g0:0  ≤  g) (gg:g=G) (yy:y=j)
  (at_node:e=1 → y=(if 0<g then 1 else 0)∧j=(if 0<G then 1 else 0))
  (rel:l  ≤  2*Z-o) (par:l%2=y) (z0:0  ≤  Z)
  (boost:b=1 → a=0 → m+1  ≤  k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2  ≤  k)
  (ke:k%2=0) (v:ℤ) (prod:R+T-(R+T)%2   ≤   v) :
  0   ≤   234*k-260*Z+72*a+104*d-36*(a%2)+780*i-36*b+26*v:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤y∧y≤1:=by have:=p.source; omega
 have hi:0 ≤ i∧i≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+i+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  have lead:=p.leading_odd
  clear * - hq lead pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)  ≤  θ-(m+1)/2-a+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear * - pos; omega
   rw[c] at lead
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a  ≤  4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i  ≤  2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i  ≤  k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a  ≤  4*R:=by clear * - pl hu hm; omega
 have ft:=p.fourth
 have hp:=p.quartic
 have lower:4*Z  ≤  π₀+1-y:=by
  by_cases z:0< Z
  ·have hz:=p.denominator
   obtain ⟨_,ll⟩:=p.second_companion z
   clear * - ll ft hz hy; omega
  ·clear * - z hp ha hi hy; omega
 have cc:π₀=a+3*i∨π₀=4*m+4*i-e∨π₀=2*m+a+2*i-h:=by clear * - hp; omega
 have he:i  ≤  e∧e  ≤  1:=by have:=p.site; omega
 have P:0  ≤  117*k-130*Z+36*a+52*d-18*(a%2)+390*i-18*b+13*v:=by
  by_contra! bad
  have weak:117*(k+2*i-m)+117*m-130*Z+36*a+52*d-18*(a%2)+156*i-18*b+13*R+13*T  ≤  12:=by
   clear * - bad prod
   omega
  by_cases mp:m=0
  ·have eq:π₀=a+3*i:=by clear * - hp ha hh mp hi he; omega
   rw[eq] at ft lower
   have weak' : -130*Z+36*a+52*d-18*(a%2)+138*i+13*R+13*T  ≤  12:=by
    clear * - weak kk bs mp
    omega
   by_cases low:Z  ≤  i
   ·have cost:105*a+208*d-72*(a%2)-33*i  ≤  61:=by
     clear * - low mp weak' rl ft
     omega
    have bound:a≤1:=by clear * - cost fee hi hy; by_cases d0:0≤d<;>omega
    have tt : -i≤T:=by clear * - bound hi ft; omega
    have rr : -i≤R:=by clear * - bound mp hi rl; omega
    have d0:d≥0:=by
     clear * - bound tt rr low weak' mp hi hy ha fee lower
     by_cases ix:i=0<;>omega
    clear * - rr tt d0 low bad prod bound ha kk mp bs boost hi
    by_cases u:a=0<;>by_cases ix:i=0<;>omega
   ·have bound:i=0∧a=3∧y=0∧Z=1∧d=1∧h=1:=by
     have low':3+i+y≤a:=by clear * - low lower; omega
     have dx:1≤d:=by clear * - low' fee hy; omega
     have cost : -25*a+208*d-72*(a%2)+97*i+130*y+130*(a+3*i+1-y-4*Z)+26*(2*R+a+i)  ≤  191:=by
      clear * - ft weak'; omega
     have rr:0≤2*R+a+i:=by clear * - rl mp; omega
     have tight:4*Z=a+3*i+1-y:=by
      have rough:108*d-72*(a%2)+72*i+55*y+130*(a+3*i+1-y-4*Z)  ≤  191:=by
       clear * - cost fee rr; omega
      clear * - dx rough lower hi hy
      by_contra ht
      have w:i=0∧y=0∧a+3*i+1-y-4*Z=1:=by omega
      omega
     have minR:1-y≤2*R+a+i:=by clear * - tight rr hy; omega
     have bill : -25*a+208*d-72*(a%2)+97*i+104*y  ≤  165:=by
      clear * - tight cost minR; omega
     clear * - dx tight bill low' hi hy fac hh
     by_cases ix:i=0<;>by_cases yy:y=0<;>omega
    clear * - bound mp tiny weak ft rl bs
    omega
  have eq:π₀=4*m+4*i-e:=by
   rcases cc with eq|eq|eq
   ·clear * - eq ft lower weak kd hm ha hi fee dd rl hy bs mp
    omega
   ·exact eq
   ·clear * - eq ft lower weak kd hm ha hi fee dd rl hy bs hh mp
    by_cases dx:d= -1<;>omega
  have tl : -m-i  ≤  T:=by clear * - eq he hi ft; omega
  have zl:Z  ≤  m+i:=by clear * - eq he hi lower hy; omega
  have pos:0< Z:=by clear * - weak tl hm mp ha dd hi rl bs kk; omega
  have hz:=p.denominator
  obtain ⟨u,_⟩:=p.second_companion pos
  have hg:Z  ≤  m+i-g:=by
   have cases:Z ≤ -R∨Z ≤ m+i-g:=by clear * - tl hz u; omega
   rcases cases with hr|hg
   ·have only:m=2∧i=0∧d=0∧a=3:=by
     clear * - hr tl zl hi ha hy rl fee hm mp weak kd bs
     by_cases dx:d  ≤  0
     ·by_cases sx:a  ≤  1
      ·omega
      ·by_cases ax:a=3<;>by_cases it:i=0<;>omega
     ·omega
    clear * - only tl zl bad prod rl bs kk
    omega
   ·exact hg
  have q:117*(k+2*i-m)-26*m+36*a+52*d-18*(a%2)+13*i-18*b+13*R+130*g  ≤  12:=by
   clear * - weak hg tl
   omega
  have extra (aa:a=0):b  ≤  k+2*i-m:=by clear * - aa bs boost hi kk; omega
  have sgn:d≥0∨(d= -1∧i=1∧y=1∧a=0):=by clear * - hi hy fee ha; omega
  by_cases heavy:θ-m<(m+1)/2
  ·obtain ⟨pp,f⟩:=hard heavy
   have r0:234*(k+2*i-m)-65*m+59*a+130*d-36*(a%2)+13*i-36*b+13*y+286*g  ≤  24:=by
    clear * - q pp ho hθ
    omega
   have endgame:m=2∧i=0∧((a=0∧d=1∧0≤R)∨(a=3∧d=0 ∧ -2≤R)):=by
    clear * - r0 f hi hy ha fee kd kk bs hm mp g0 sgn extra pp hθ ho
    rcases f with f|f
    ·have low:234*(k+2*i-m)-6*a+130*d-36*(a%2)+78*i-36*b+78*y+26*g  ≤  24:=by
      clear * - f r0; omega
     rcases sgn with ds|ds
     ·have rough:234*(k+2*i-m)+106*d-36*(a%2)+36*i+60*y+26*g  ≤  24:=by
       clear * - low fee bs; omega
      have gzero:g=0∧d=0∧k+2*i=m:=by
       have dc:d=0:=by clear * - rough ds hi hy kk g0; omega
       have disc:0 ≤  -36*(a%2)+36*i+60*y:=by
        clear * - dc hi hy fee ha
        by_cases aa:a=0<;>by_cases yy:y=0<;>omega
       clear * - rough dc kk g0 disc
       omega
      have main:a=3∧y=1∧i=0:=by
       clear * - low gzero hm mp f hi hy ha fee bs
       by_cases yy:y=0<;>omega
      clear * - main gzero mp hm f kd pp hθ ho
      omega
     ·have hb:=extra ds.2.2.2
      clear * - low hb kd ds g0
      omega
    ·have low:702*(k+2*i-m)+177*a+130*d-108*(a%2)+169*i-108*b+39*y+78*g  ≤  202:=by
      clear * - f r0; omega
     have bill:0  ≤  234*(k+2*i-m)+59*a-36*(a%2)+13*i-36*b:=by
      clear * - kd ha hi bs extra
      by_cases aa:a=0<;>omega
     rcases sgn with ds|ds
     ·have dx:d=1∧g=0:=by
       have lift:0  ≤  702*(k+2*i-m)+177*a-108*(a%2)+169*i-108*b:=by
        clear * - bill hi; omega
       have strength:130*d+78*g  ≤  202:=by clear * - low lift hy; omega
       have mass : -65*m+130*d+286*g  ≤  24:=by clear * - r0 bill hy; omega
       clear * - f strength mass hm mp ds hi g0
       by_cases d0:d=0
       ·have mq:m≤4*g:=by clear * - d0 f hi; omega
        omega
       ·omega
      have main:m=2∧i=0:=by clear * - dx mp hm f r0 bill hi hy; omega
      have pay:59*a-36*(a%2)+13*y  ≤  24:=by clear * - r0 main dx bs kd; omega
      clear * - main pay ha hy dx pp hθ ho
      by_cases aa:a=0<;>omega
     ·clear * - bill f r0 hi hy hm mp ds g0
      omega
   clear * - endgame tl zl bad prod bs kk
   omega
  ·have lo:(m+1)/2-i  ≤  a+2*R:=by clear * - heavy pl; omega
   have bill:0  ≤  468*(k+2*i-m)+118*a-72*(a%2)+26*i-72*b:=by
    clear * - ha hi bs extra kd
    by_cases aa:a=0<;>omega
   have pay : -91*m+208*d+520*g  ≤  48:=by clear * - bill q lo; omega
   have small:m=2∧d=1∧g=0:=by
    clear * - heavy pay ho hθ hm mp g0 hy
    omega
   clear * - small lo q extra hi ha bs kd
   by_cases aa:a=0<;>by_cases it:i=0<;>omega
 linarith only[P]
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end
section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem rowLog (p:Rows) (bs:0≤ b∧b≤ i)
  (g0:0≤ g) (gg:g=G) (yy:y=j)
  (at_node:e=1 → y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤ Z)
  (boost:b=1 → a=0 → m+1≤ k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k)
  (v J W H:ℤ) (hn:0≤ H)
  (je:2*J=o-l+2*zd-2*a) (we:2*W=k-2*a+4*H)
  (ge:(g-zd)%2=0) (dw:W-W%2-J-g+zd≤ v) (dj : -(J%2)≤ v) :
  0≤k-l+d+5*i-b+zd+v:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have den:=p.denominator
 clear * - hm hu kd hl ha hh hy hi ho hf hθ den hn je we dw dj bs boost
 by_cases light:l≤2*i
 ·clear * - light hm kd ha hh hy hi ho hf bs boost den je dj
  by_contra bad
  have dd : -i≤d:=by clear * - ha hh hy hi ho hf; omega
  have low : -2*i≤k:=by omega
  have even:l%2=y:=by clear * - je ho hy; omega
  by_cases i0:i=0
  ·have c:l=0∧d=0∧zd=0:=by clear * - bad dj low light i0 dd bs den; omega
   have a0:a=0:=by clear * - i0 c even ho hf ha hh; omega
   omega
  ·by_cases neg:d<0
   ·have c:y=1∧a=0:=by clear * - neg ho hf hy hi ha hh; omega
    by_cases b1:b=1
    ·have hb:=boost b1 c.2
     omega
    ·omega
   ·have c:k= -2∧b=1∧l=2∧d=0∧zd=0:=by
     clear * - bad dj low light neg hi bs den i0; omega
    have a1:a=1:=by
     have hb:=boost c.2.1
     clear * - c hb hm hi even ho hf hh ha; omega
    omega
 ·have high:l≤2*m-θ+2*i:=by omega
  by_contra bad
  have bound:m+2*i+3*(k+2*i-m)+2*d<2*b+2:=by
   clear * - high bad den hn je we dw ho hθ
   omega
  have m0:0< m:=by clear * - light high hu; omega
  have dd:0≤d+y:=by
   have he:i≤1:=by omega
   clear * - hh hf ho he ha hy
   omega
  clear * - bound m0 dd hf ho hh ha hy kd hi we bs boost
  have low:m≤k+2*i:=by omega
  have eq:m=k+2*i:=by omega
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end
section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem rowBase (p:Rows) (bs:0≤ b∧b≤ i)
  (g0:0≤ g) (gg:g=G) (yy:y=j)
  (at_node:e=1 → y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤ Z)
  (boost:b=1 → a=0 → m+1≤ k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k) :
  0≤15*k-20*Z+3*a+6*d+2*o-a%2+50*i-2*b:=by
 have si:=p.site
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:=p.source
 have hj:=p.second_source
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hq:=p.second_wronskian
 have den:=p.denominator
 have pol:=p.polar
 have pl:=p.polar_lower
 have lead:=p.leading_odd
 have hp:=p.quartic
 have ft:=p.fourth
 have zz:=p.second_companion
 clear p
 subst G j
 clear hj par rel hl
 rcases (show (i=0∧e=0∧b=0)∨(i=0∧e=1∧b=0)∨(i=1∧e=1∧b=0)∨(i=1∧e=1∧b=1) by clear * - si bs; omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
  (rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;> grind (splits:=25) -ring)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem rowNonzero (p:Rows) (bs:0≤ b∧b≤ i) (g0:0≤ g) (G0:0≤ G)
  (at_node:e=1 → y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (par:l%2=j) (z0:0≤ Z) (boost:b=1 → a=0 → m+1≤ k+2*i)
  (P wp:ℤ) (wp0:0≤ wp) (cross:P=d+2*wp)
  (pay:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P) :
  0≤6*k-4*l-2*Z+a+11*d-4*o-a%2+28*i-6*b+3*P:=by
 have si:=p.site
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:=p.source
 have hj:=p.second_source
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hq:=p.second_wronskian
 have den:=p.denominator
 have pol:=p.polar
 have pl:=p.polar_lower
 have lead:=p.leading_odd
 have hp:=p.quartic
 have ft:=p.fourth
 have zz:=p.second_companion
 have cut:=p.uA99 par
 by_cases good:0≤k-l+d-j+6*i-2*b+P
 ·clear * - good cut ho; omega
 have ii:0≤i∧i≤1:=by clear * - si; omega
 have ev:(k-l+d-j+6*i-2*b+P = -1)∧i=1∧b=1∧a=0∧j=1∧k=m-1∧m%2=0:=by
  clear * - good ii hm hu kd hl ha hh hy hj ho hf hθ pol bs par boost cross wp0 pay
  by_cases lo:2*m≤θ
  ·omega
  have high:l≤2*m-θ+2*i:=by omega
  clear hl lo
  by_cases light:m≤θ
  ·omega
  have eq:=pol (by omega)
  clear pol
  by_cases small:θ-(m+1)/2-h-i≤0
  ·omega
  ·omega
 obtain ⟨bad,rfl,rfl,rfl,rfl,rfl,even⟩:=ev
 have hi:e=1:=by clear * - si;omega
 have upper:Z≤m+1:=by
  clear * - zz hp ft den hm hh hi
  by_cases z:0<Z
  ·have u:=(zz z).2;omega
  ·omega
 have tight:l+2*Z≤3*m+3:=by
  by_cases big:m+1<l
  ·have high:l≤2*m-θ+2∧θ≤m∧0<m:=by clear * - hl big even hm par hu;omega
   have eq:=pol (by omega)
   have gt:1+m+1-2*((max 0 (θ-(m+1)/2-0)+1)/2)≤4*G:=by
    clear * - eq lead hθ hq ho;omega
   have zbound:Z≤ -R∨Z≤m+1-G∨Z≤0:=by
    clear * - zz hp ft den hm hh hi
    by_cases z:0<Z
    ·have u:=(zz z).1;omega
    ·omega
   clear * - zbound eq gt high hu even;omega
  ·clear * - big upper;omega
 clear * - tight bad ho;omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
end
end
end
end
end
