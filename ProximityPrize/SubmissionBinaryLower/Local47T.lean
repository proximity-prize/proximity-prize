import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma row47T (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(bs:0≤b∧b ≤ i)(aq:e=1 → y=(if 0<g then 1 else 0))(ai:l≤2*Z-o)(ax:l%2=y)(z0:0≤Z)(boost:b=1 → a=0 → m+1≤k+2*i)(au:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(av:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(aw:b=1 → a=1 → k= -2 → 0≤ R)(aj:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(ab:(k+2*a)%4=0)(ae:(R-T)%4=0)(go:(g-zd)%4=0)(xe:4*ξ=k+4*H-2*a-4*R)(ye:4*ψ=o+2*g-l-2*a-4*R)(lc:T-ψ%2≤ v)(lv:T+ξ-ξ%2-ψ≤ v) :
  0≤3*k-l-2*Z+a+4*d-2*o+9*i+zd:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have t:=p.second_factor
 have s:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have aa:=p.wronskian
 have hq:=p.second_wronskian
 have r:=p.denominator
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
 have kk:m-2*i≤ k:=by clear*-kd;omega
 have az:a%2≤ a:=by clear*-ha;omega
 have ar:a%2≤ d+y+i:=by clear*-fee ha c f;omega
 have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu s;omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro ac
  have:=(pc ac).2
  clear*-this ft r f;omega
 have base:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear*-hp ha c f q;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-s hh hp;omega
 have k2:k%2=0:=by clear*-ab;omega
 have an:3*k-4*Z+a+2*d-y+9*i+zd≤3*k-l-2*Z+a+4*d-2*o+9*i+zd:=by
  clear*-ai t;omega
 by_contra! bad
 have loss:3*k-4*Z+a+2*d-y+9*i+zd<0:=an.trans_lt bad
 have mid:3*k-l-2*Z+a-2*y+9*i+zd<0:=by clear*-bad t;omega
 have al:m+a≤5∨l≤2*m-θ+2*i:=by
  clear*-sq mid base hl kk c s f ha r
  omega
 rcases sq with light|heavy
 ·have x:m≤2∧k+2*i=m∧d≤1:=by
   clear*-loss kk k2 base light c f r dd s
   omega
  clear*-x mid loss kk base light c f r fee dd s ha g0 aa t hq bo pc ft hl ab ye ae go
  have le:=x.1
  interval_cases m <;> first | omega | grind (liaSteps:=6800) (splits:=40) -ring
 have ah:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases ac:0< Z
  ·have:=(pc ac).1
   clear*-this r;omega
  ·clear*-z0 ac;omega
 have ad : -m-i≤ T:=by clear*-heavy ft c;omega
 have zz:Z≤ m+i:=by clear*-heavy base c f;omega
 have bound:3*m≤4*d+2*y+4*g ∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear*-this aj aa hq t
   by_cases ac:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear*-up aa t;omega
 have x:a≤5∧d≤5∧k+2*i≤ m+2:=by
  clear*-loss kk zz ad ah bound rl c f dd ha s bs g0 r fee base heavy
  omega
 have w:k+2*i=m∧m+i-g-2≤ Z:=by
  clear*-loss kk zz ad ah bound rl c f dd ha s bs g0 r fee base heavy ab x
  omega
 have af:(o+2*zd-l-2*a)%4=0:=by clear*-ye go;omega
 have nt:0< Z:=by
  by_contra! hz0
  have h1:Z=0∧y=1∧i=0∧m=0∧a=0∧zd=0∧d=0:=by
   clear*-hz0 loss w ha s dd f c r;omega
  clear*-h1 mid ai t af w;omega
 rcases ah with z|zr|zt
 ·omega
 ·have m5:m≤5:=by
   clear*-loss zr w ha s dd f c r rl x;omega
  clear*-nt zr m5 loss mid al w x c f fee dd ha s g0 aa t hq bo pc ft hl ab ye ae go r pl po base heavy ad zz bound rl af
  interval_cases m <;> first | omega | grind (liaSteps:=6800) (splits:=40) -ring
 have u:4*g+a+2*d-y-i+zd< m:=by clear*-zt loss w ad;omega
 have n:m-4*g≤5∧zd≤4:=by
  clear*-u x bound c f dd ha r fee g0 s
  omega
 have cases:m=4*g-2∨m=4*g∨m=4*g+2∨m=4*g+4:=by
  clear*-u n ab w c f dd ha r;omega
 have ak:3*m+a+2*d-y+3*i+zd+4*g+4*T<0:=by
  clear*-loss w zt;omega
 by_cases ag:θ-m<(m+1)/2
 ·have eq:=po ag
  have low:m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
   clear*-eq aj aa hq t
   by_cases ac:0≤θ-(m+1)/2-a-e+i<;>omega
  have am:(2*d+y+2*zd-m-i-a-2*T)%8=0:=by
   clear*-eq ae go t aa;omega
  clear*-cases u n ak ad low c f dd ha r fee ab w am go nt s g0
  rcases cases with eq|eq|eq|eq<;>subst m<;>first | omega | grind (liaSteps:=3400) -ring
 have sm:m≤6:=by
  clear*-ag u c f ha r t aa dd x
  omega
 clear*-ag sm cases u n ak ad zt loss mid al w x c f fee dd ha s g0 aa t hq bo pc ft hl ab ye ae go r pl base heavy rl af nt ai
 have ap : m % 2 = 0:=by clear*-cases;omega
 have ao : g = 0 ∨ g = 1 ∨ g = 2:=by clear*-cases sm g0 u n;omega
 subst heavy
 rcases (show m=0∨m=2∨m=4∨m=6 by clear*-s sm ap;omega) with rfl|rfl|rfl|rfl <;>
  rcases ao with rfl|rfl|rfl <;>
  first | omega |
   (rcases (show (i=0∧e=0)∨(i=0∧e=1)∨(i=1∧e=1) by clear*-c;omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    (have hk : k = _:=eq_sub_of_add_eq w.1;subst hk;omega))
