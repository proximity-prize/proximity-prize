import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
lemma uDIY (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(bs:0≤b∧b ≤ i)(ag:e=1 → y=(if 0<g then 1 else 0))(al:l≤2*Z-o)(ak:l%2=y)(z0:0≤Z)(boost:b=1 → a=0 → m+1≤k+2*i)(ah:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(ai:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(aj:b=1 → a=1 → k= -2 → 0≤ R)(aa:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(r:(k+2*a)%4=0)(eq:2*U=R-T)(pay:T+U-U%2≤ v) :
  0≤3*k-4*Z+2*a+2*d-4*(a%2)+12*i:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have t:=p.second_factor
 have n:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have x:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have f:0≤ y∧y≤1:=by have:=p.source;omega
 have c:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have fac:a+h=4*d+3*y:=by clear*-hf t;omega
 have fee:a≤4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -i≤ d:=by clear*-fee ha c f;omega
 have w:m-2*i≤ k:=by clear*-kd;omega
 have az:a%2≤ a:=by clear*-ha;omega
 have ac:a%2≤ d+y+i:=by clear*-fee ha c f;omega
 have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu n;omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro s
  have:=(pc s).2
  clear*-this ft hz f;omega
 have base:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear*-hp ha c f q;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-n hh hp;omega
 have k2:k%2=0:=by clear*-r;omega
 rcases sq with light|heavy
 ·clear*-w k2 r base light c f az ac fee dd ha n
  grind (liaSteps:=2400) -ring
 have ae:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases s:0< Z
  ·have:=(pc s).1
   clear*-this hz;omega
  ·clear*-z0 s;omega
 rcases ae with z|zr|zt
 ·clear*-z w k2 r c f fee dd ha n
  grind (liaSteps:=2400) -ring
 ·have zz:4*Z≤ m+2*i+2*a:=by clear*-zr rl;omega
  clear*-zz c f fee dd ha n kd r
  grind (liaSteps:=3200) -ring
 have af : -m-i≤ T:=by clear*-heavy ft c;omega
 have zz:Z≤ m+i-g:=by clear*-af zt;omega
 have bound:3*m≤4*d+2*y+4*g ∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear*-this aa x hq t
   by_cases s:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear*-up x t;omega
 by_contra! bad
 have ab:4*g+2*a+2*d+2*i+1≤ m+4*(a%2):=by
  clear*-bad w zz;omega
 have ad:a≤4∧d≤5∧k+2*i≤ m+2:=by
  clear*-bad w zz ab bound c f dd ha n g0
  grind (liaSteps:=4000) -ring
 clear*-bad base bound zz ab ad c f fee dd ha n kd r pe x hq t po pl ft heavy aa zt g0
 grind (liaSteps:=8500) (splits:=40) -ring
end
section
lemma uBFH (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(r:0≤b∧b ≤ i)(ai:e=1 → y=(if 0<g then 1 else 0))(ap:l≤2*Z-o)(ao:l%2=y)(z0:0≤Z)(boost:b=1 → a=0 → m+1≤k+2*i)(ak:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(al:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(an:b=1 → a=1 → k= -2 → 0≤ R)(ae:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(t:(k+2*a)%4=0)(eq:2*U=R-T)(pay:T+U-U%2≤ v) :
  0≤21*k-20*Z+6*a+4*d+68*i-4*b+8*v:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have n:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ac:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have f:0≤ y∧y≤1:=by have:=p.source;omega
 have c:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have fac:a+h=4*d+3*y:=by clear*-hf ho;omega
 have fee:a≤4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -i≤ d:=by clear*-fee ha c f;omega
 have kk:m-2*i≤ k:=by clear*-kd;omega
 have az:a%2≤ a:=by clear*-ha;omega
 have aj:a%2≤ d+y+i:=by clear*-fee ha c f;omega
 have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu n;omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro af
  have:=(pc af).2
  clear*-this ft hz f;omega
 have base:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear*-hp ha c f q;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-n hh hp;omega
 have k2:k%2=0:=by clear*-t;omega
 have s:4*R+4*T-8≤8*v:=by clear*-pay eq;omega
 have bt:a=0 → b≤ k+2*i-m:=by clear*-kk boost c r;omega
 by_contra! bad
 rcases sq with light|heavy
 ·have ad:k+2*i=m∧(m=0∨m=2):=by
   clear*-bad kk base ft ro s light fee c f r k2 n
   omega
  clear*-bad ad base ft ro s light fee c f r ha eq pay t bt
  obtain ⟨eqm,w|w⟩:=ad<;>subst m<;>rcases (show i=0∨i=1 by clear*-c;omega) with rfl|rfl <;>
   grind (liaSteps:=3400) -ring
 have z : -m-i≤ T:=by clear*-heavy ft c;omega
 have zz:Z≤ m+i:=by clear*-heavy base c f;omega
 have nz:0< Z:=by
  clear*-bad kk rl s z c f dd ha n r k2 ro heavy bt eq pay t
  grind (liaSteps:=2300) -ring
 have x:Z≤ -R∨Z≤ -g-T:=by
  have:=(pc nz).1
  clear*-this hz;omega
 have bound:3*m≤4*d+2*y+4*g ∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear*-this ae ac hq ho
   by_cases af:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear*-up ac ho;omega
 have ru:4*R≥4*d+2*y+4*g-2*m-2*i-2*a∨4*R≥ m-2*i-2*a:=by
  clear*-po pl ho ac
  by_cases up:θ-m<(m+1)/2<;>omega
 have top:k+2*i=m:=by
  clear*-bad kk rl s z zz x bound ru c f dd ha n r k2 g0
  grind (liaSteps:=3500) -ring
 have aa:0≤ a∧a≤6 ∧ -1≤ d∧d≤7:=by
  clear*-bad top rl s z zz x bound ru c f dd ha n r g0 fee t
  grind (liaSteps:=4400) -ring
 have ab:m+i-1≤ Z ∧ -m-i≤ T∧k%2=0:=by
  clear*-bad top aa rl s z zz x bound ru c f dd ha n r g0 fee t
  grind (liaSteps:=2800) -ring
 have gf:0≤ g∧(g≤1∨Z≤ -R):=by
  clear*-ab x g0;omega
 have ms:m≤14:=by
  clear*-bound aa ab gf rl fee c f n
  grind (liaSteps:=2600) -ring
 clear*-ms bad top aa s z zz x bound ru c f fee n r g0 t pe eq pay bt ae ho ac hq po pl base heavy ab gf
 obtain ⟨nm,am,dl,dh⟩:=aa
 have ag : 0 ≤ m:=n
 have ah : m % 2 = 0:=by clear*-top ab;omega
 subst heavy
 rcases (show m=0∨m=2∨m=4∨m=6∨m=8∨m=10∨m=12∨m=14 by clear*-ag ms ah;omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rcases (show (i=0∧e=0)∨(i=0∧e=1)∨(i=1∧e=1) by clear*-c;omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   (have hk : k = _:=eq_sub_of_add_eq top;subst hk;grind (liaSteps:=3500) (splits:=30) -ring))
end
section
lemma row47P (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(r:0≤b∧b ≤ i)(an:e=1 → y=(if 0<g then 1 else 0))(al:l≤2*Z-o)(ar:l%2=y)(z0:0≤Z)(boost:b=1 → a=0 → m+1≤k+2*i)(ah:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(ap:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(aq:b=1 → a=1 → k= -2 → 0≤ R)(af:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(t:k%2=0)(pay:R+T-(R+T)%2≤ v) :
  0≤12*k-l-6*Z+4*a-o-a%2+40*i-3*b+4*v:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have z:=p.second_factor
 have n:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ab:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have f:0≤ y∧y≤1:=by have:=p.source;omega
 have c:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have fac:a+h=4*d+3*y:=by clear*-hf z;omega
 have fee:a≤4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -i≤ d:=by clear*-fee ha c f;omega
 have kk:m-2*i≤ k:=by clear*-kd;omega
 have az:a%2≤ a:=by clear*-ha;omega
 have ao:a%2≤ d+y+i:=by clear*-fee ha c f;omega
 have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu n;omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro ag
  have:=(pc ag).2
  clear*-this ft hz f;omega
 have base:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear*-hp ha c f q;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-n hh hp;omega
 have k2:=t
 have s:4*R+4*T-4≤4*v:=by clear*-pay;omega
 have bt:a=0 → b≤ k+2*i-m:=by clear*-kk boost c r;omega
 by_contra! bad0
 have bad:12*k-8*Z+4*a-a%2+40*i-3*b+4*v<0:=by clear*-bad0 al;omega
 rcases sq with light|heavy
 ·have ae:k+2*i=m∧(m=0∨m=2):=by
   clear*-bad kk base ft ro s light fee c f r k2 n
   omega
  clear*-bad ae base ft ro s light fee c f r ha pay t bt tp ah fac pc hz
  obtain ⟨eqm,w|w⟩:=ae<;>subst m<;>rcases (show i=0∨i=1 by clear*-c;omega) with rfl|rfl <;>
   grind (liaSteps:=3400) -ring
 have x : -m-i≤ T:=by clear*-heavy ft c;omega
 have zz:Z≤ m+i:=by clear*-heavy base c f;omega
 have nz:0< Z:=by
  clear*-bad kk rl s x c f dd ha n r k2 ro heavy bt pay t tp
  grind (liaSteps:=2300) -ring
 have aa:Z≤ -R∨Z≤ -g-T:=by
  have:=(pc nz).1
  clear*-this hz;omega
 have bound:3*m≤4*d+2*y+4*g ∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear*-this af ab hq z
   by_cases ag:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear*-up ab z;omega
 have ru:4*R≥4*d+2*y+4*g-2*m-2*i-2*a∨4*R≥ m-2*i-2*a:=by
  clear*-po pl z ab
  by_cases up:θ-m<(m+1)/2<;>omega
 have top:k+2*i=m:=by
  clear*-bad kk rl s x zz aa bound ru c f dd ha n r k2 g0 fee
  grind (liaSteps:=3500) -ring
 have ad:0≤ a∧a≤5:=by
  clear*-bad top rl s x zz aa bound ru c f dd ha n r g0 fee t
  grind (liaSteps:=4400) -ring
 have gr:4*R≥4*d+4*y-4*g-4*a∨4*R≥2*y-8*g+m-2*a-2:=by
  clear*-bo ab z hq
  by_cases h:0<θ-(m+1)/2-a<;>omega
 have ac:m+i-1≤ Z∧m≤10∧k%2=0:=by
  clear*-bad top ad rl s x zz aa bound ru c f dd ha n r g0 fee t gr
  grind (liaSteps:=3400) -ring
 have gf:0≤ g∧(g≤1∨Z≤ -R):=by
  clear*-ac aa g0 x;omega
 clear*-bad top ad s x zz aa bound ru c f fee n r g0 t pay bt z ab hq pl base heavy ac gf gr pc hz tp ro af bo
 obtain ⟨nm,am⟩:=ad
 have aj : 0 ≤ m:=n
 have ai : m ≤ 10:=ac.2.1
 have ak : m % 2 = 0:=by clear*-top ac;omega
 rcases (show m=0∨m=2∨m=4∨m=6∨m=8∨m=10 by clear*-aj ai ak;omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rcases (show i=0∨i=1 by clear*-c;omega) with rfl|rfl <;> grind (liaSteps:=3500) (splits:=20) -ring)
