import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.AlphaRow680
import ProximityPrize.SubmissionBinaryLower.AlphaRow681
import ProximityPrize.SubmissionBinaryLower.AlphaRow682
import ProximityPrize.SubmissionBinaryLower.AlphaRow683
import Mathlib.Tactic.IntervalCases

section Batch68GroupOfNativeCompanionNonzeroScalar6432
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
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
 have cut:=p.nonzero_cross_add6430 par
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
end Batch68GroupOfNativeCompanionNonzeroScalar6432

section Batch68Local47T
set_option linter.all false

set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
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
 interval_cases m<;>grind (liaSteps:=15800) (splits:=50) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end Batch68Local47T

section Batch68GroupOfCrossZero41
set_option linter.all false

section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s:ℤ}
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem product41 (p:Rows) (yy:y=j) (bs:0≤ b∧b≤ i)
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
end
end Batch68GroupOfCrossZero41
