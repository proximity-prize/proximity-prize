import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma row50T (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(bs:0≤b∧b ≤ i)(ac:e=1 → y=(if 0<g then 1 else 0))(aj:l≤2*Z-o)(ai:l%2=y)(z0:0≤Z)(boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)(al:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(am:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(an:b=1 → a=1 → k= -2 → 0≤ R)(ag:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(v:(k+2*a)%4=0)(go:(g-zd)%4=0)(af:0≤3*k-l-2*Z+a+4*d-2*o+9*i+zd) :
  0≤3*k-l-2*Z+a+6*d-3*o+(a%2)+10*i-2*b+2*zd:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have s:=p.second_factor
 have c:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ab:=p.wronskian
 have hq:=p.second_wronskian
 have f:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have t:0≤ y∧y≤1:=by have:=p.source;clear*-this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;clear*-this;omega
 have fac:a+h=4*d+3*y:=by clear*-hf s;omega
 have fee:a≤4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -i≤ d:=by clear*-fee ha hi t;omega
 have kk:m-2*i≤ k:=by clear*-kd;omega
 have az:a%2≤ a:=by clear*-ha;omega
 have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu c;omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro r
  have:=(pc r).2
  clear*-this ft f t;omega
 have aa:4*Z≤π₀+1-y:=by
  by_cases f:0< Z
  ·exact h4 f
  ·clear*-f hp t ha hi;omega
 by_contra! bad
 have ad:i=1∧e=1∧b=1∧y=1∧zd=0∧a%2=0∧3*k+a+7=l+2*Z:=by
  clear*-v bad af s hi t f ai bs
  omega
 obtain ⟨i1,e1,b1,y1,zd0,ae,goal⟩:=ad
 have w:4≤ g:=by
  have:=ac e1
  clear*-go y1 zd0 this
  split at this<;>omega
 have n:m-1≤ k:=by
  by_cases mm:0< m
  ·have:=boost b1 (.inr mm)
   clear*-this i1;omega
  clear*-mm kk i1 c v ae;omega
 have q : -1≤ o:=by clear*-s dd i1 y1;omega
 have x:3*k+a+7+o≤4*Z:=by clear*-goal aj;omega
 have kn:0≤ k:=by clear*-v n c;omega
 have z:π₀=4*m+3:=by
  clear*-x n aa hp e1 i1 y1 hh c q kn
  omega
 have ak : -m-1≤ T:=by clear*-z ft;omega
 have r:0< Z:=by clear*-x n c ha q;omega
 have ah:=(pc r).1
 have gm:a+o+4*g≤ m:=by
  clear*-ah zd0 rl i1 ak x n c ha q w aa z y1
  omega
 have low:θ-m<(m+1)/2:=by clear*-ab gm ha c w;omega
 have eq:=po low
 clear*-low eq ag ab hq s gm c ha e1 i1 y1 q w
 by_cases r:0≤θ-(m+1)/2-a-e+i<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma row50E (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(bs:0≤b∧b ≤ i)(ap:e=1 → y=(if 0<g then 1 else 0))(x:l≤2*Z-o)(aG:l%2=y)(z0:0≤Z)(boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)(aD:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(aE:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(aF:b=1 → a=1 → k= -2 → 0≤ R)(ay:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(ab:(k+2*a)%4=0)(t:2*U=R-T)(pay:T+U-U%2≤ v)(je:(o-l+2*zd-2*a)%4=0)(go:(g-zd)%2=0) :
  0≤9*k-l-2*Z+3*a+3*d-2*o-(a%2)+33*i-5*b+zd+8*v:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have s:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ae:=p.wronskian
 have hq:=p.second_wronskian
 have n:=p.denominator
 have hp:=p.quartic
 have ft:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have f:0≤ y∧y≤1:=by have:=p.source;clear*-this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;clear*-this;omega
 have fac:a+h=4*d+3*y:=by clear*-hf s;omega
 have fee:a≤4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -i≤ d:=by clear*-fee ha hi f;omega
 have kk:m-2*i≤ k:=by clear*-kd;omega
 have az:a%2≤ a:=by clear*-ha;omega
 have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu hm;omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro af
  have:=(pc af).2
  clear*-this ft n f;omega
 have ai:4*Z≤π₀+1-y:=by
  by_cases n:0< Z
  ·exact h4 n
  ·clear*-n hp f ha hi;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-hm hh hp;omega
 have vv : -π₀-1≤4*v:=by
  clear*-ft ro t hi pay
  by_cases su:U<0<;>omega
 by_contra! neg
 have ag:9*k-4*Z+3*a+d-y-(a%2)+33*i-5*b+zd+8*v<0:=by
  clear*-neg x s;omega
 have k2:k%2=0:=by clear*-ab;omega
 have od:a%2≤1:=by omega
 have eb:e=0∨e=1:=by clear*-hi;omega
 have ib:i=0∨i=1:=by clear*-hi;omega
 have yb:y=0∨y=1:=by clear*-f;omega
 by_cases ah:π₀≤2*m+a+3*i
 ·have ao:m=0∧k= -2*i:=by
   clear*-ai ag ah vv kk k2 od bs dd hi n hm;omega
  have low:4*v≥ -a-3*i∧4*Z≤ a+3*i∧a%2=i:=by
   clear*-ah ao ab vv ai f hi;omega
  have dn:0≤ d:=by clear*-low fee f hi ha;omega
  have aB:d=0∧zd=0∧y=1∧a+3*i=4*Z∧l=2*Z-o:=by
   clear*-neg low s ao n bs f dn x
   omega
  clear*-neg low fee x s ao dn hi n bs ib aB ha je
  rcases ib with rfl|rfl<;>omega
 have ad:=sq.resolve_left ah
 have pm:0< m:=by clear*-ad ah ha hi;omega
 have tt : -m-i≤T:=by clear*-ad ft hi;omega
 have zz:Z≤ m+i:=by clear*-ad ai hi f;omega
 have ar:4*R+4*T-8≤8*v:=by clear*-t pay;omega
 have top:k+2*i=m:=by
  clear*-ag kk ar zz tt rl az dd hi f bs n ai ad
  by_cases dn:d<0<;>omega
 have aj:b=0:=by
  clear*-boost bs top hm hi hp ad ha;omega
 have rem:4*(m+i-Z)+(4*R+m+2*i+2*a)+4*(T+m+i)+a-a%2+d-y+5*i+zd<8:=by
  clear*-top ar ag aj;omega
 have aC:(4*R+m+2*i+2*a)%4=0:=by clear*-top ab;omega
 have aa:m≥2:=by clear*-top pm ab;omega
 have al:a=1 → i=0 → y=1 → 0< g:=by
  intro h h0 y1
  have e1:e=1:=by
   by_contra mn
   have:=pe pm (by clear*-aa h h0 mn hi;omega)
   clear*-this ab top h h0 mn hi;omega
  have:=ap e1
  clear*-this y1;split at this<;>omega
 have vb : -m-i≤v:=by clear*-ad vv hi;omega
 have am:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases af:0< Z
  ·have:=(pc af).1
   clear*-this n;omega
  ·clear*-af z0;omega
 have nd:0≤ d-y+5*i+zd+a-a%2:=by
  by_contra! low
  have r:i=0∧y=1∧a≤1∧d=0∧zd=0:=by
   clear*-low az dd hi f n od;omega
  have aw:g≥2:=by
   by_contra! gn
   have gZ:g=0:=by clear*-r go g0 gn;omega
   have aA:a=1:=by clear*-r aa hu ae s gZ top ab ha;omega
   exact gn.not_ge (by have:=al aA r.1 r.2.1;clear*-this gZ;omega)
  rcases am with z|zr|zt
  ·have lm:m=2∧T= -m∧4*R+m+2*a=0:=by
    clear*-z r rem rl tt az aa;omega
   clear*-lm t ha r;omega
  ·have uu:m=2∧a=1:=by
    clear*-r zr rl rem az aa ha tt top ab;omega
   have ne:R≥0:=by clear*-uu r pl aw ae s;omega
   clear*-r rem rl zr ne uu tt;omega
  ·have an:g=2∧4*R+m+2*a=0∧T= -m:=by
    clear*-r zt rl rem aw az tt;omega
   have lo:θ=5:=by clear*-ae s r an;omega
   by_cases au:θ-m<(m+1)/2
   ·have:=po au
    clear*-this r an lo t ha;omega
   clear*-au aa r an lo top ab ha t;omega
 have mid:m+2*i+2*a<4*Z:=by clear*-nd top ag aj vb;omega
 have gr:Z+g+T≤0:=by
  have:=(pc (by clear*-ha hm hi mid;omega)).1
  clear*-this mid rl n;omega
 let w:=4*R+m+2*i+2*a
 have wn:0≤ w:=by unfold w;clear*-rl;omega
 have fb:w+4*(m+i-Z)+4*(T+m+i)+5*i+a-a%2+d-y+zd<8*(U%2):=by
  unfold w
  clear*-ag top t pay aj
  omega
 have ax:T= -m-i∧U%2=1∧w≤7∧Z≥ m+i-1∧g≤1:=by
  clear*-fb wn nd gr tt zz g0
  clear_value w
  omega
 obtain ⟨td,eq1,w7,zt,g1⟩:=ax
 have ww:w=0∨w=4:=by clear*-wn w7 aC;unfold w at *;omega
 have sh:(w+3*m+2*i-2*a)%16=8:=by unfold w;clear*-eq1 t td;omega
 have pr:(2*m≤ w∧3*m≤4*d+2*y+4*g)∨4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have t:=po q
   right;clear*-t ae s;omega
  ·left;clear*-q pl s ae;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i≤0∨2*y-8*g-w+2*m+2*e-2≤0:=by
  unfold w
  clear*-ay hq ae s
  by_cases af:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear*-af;omega
   omega
  ·left;omega
 have ac:w+4*(m+i-Z)+5*i+a-a%2+d-y+zd+(2*Z-o-l)<8:=by
  unfold w;clear*-neg t pay td top aj s;omega
 have mg:g+Z≤ m+i:=by clear*-gr td;omega
 have aq:i=1 → y=1 → g>0:=by
  intro u v
  have:=ap (by clear*-u hi;omega)
  clear*-this v;split at this<;>omega
 clear*-aq ac al mg zz ww sh pr sx aa je go x ha n dd od az hi f fee g0 s g1
 clear_value w
 rcases ww with rfl|rfl
 ·have ak:4*d+2*y+4*g=m:=by clear*-pr aa;omega
  have gg:g=0∨g=1:=by clear*-g0 g1;omega
  rcases gg with rfl|rfl
  ·have av:a=4*d+3*y+i:=by clear*-ak sx f aa hi fee;omega
   have hd:d≥2:=by clear*-av ak sh f hi dd;omega
   clear*-hd av ac zz hi f n x od;omega
  ·have sm:i=0∧d≤4∧a≤3:=by
    clear*-ac go x mg od az dd n hi f;omega
   have am:a=4*d+3*y∨(y=0∧d=0):=by
    clear*-ak sm sx fee hi dd f;omega
   clear*-ak sm am sh f hi dd fee ha;omega
 ·have sm:i=0∧a≤5∧g=0:=by
   clear*-ac go x mg zz od az dd n hi f g0 aq;by_cases gg:g=0<;>omega
  have em:m=2:=by
   clear*-ac x zz sm pr sx aa n dd hi f od
   omega
  have ea:a=1:=by clear*-sh sm em ha;omega
  have ey:y=0:=by clear*-al sm f ea;omega
  have d2:2≤ d:=by clear*-em sm pr ey;omega
  clear*-em sm ey ea d2 je go n s x zz ac;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma row50P (p:Rows)(g0:0≤g)(gg:g=G)(yy:y=j)(f:0≤b∧b ≤ i)(af:e=1 → y=(if 0<g then 1 else 0))(an:l≤2*Z-o)(am:l%2=y)(z0:0≤Z)(boost:b=1 → (a=0∨0< m) → m+1≤k+2*i)(aj:i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)(hn:0≤H)(hc:H+i≤1)(ex:0≤Ex)(ak:H≤ Ex)(site:e=1 → i=0 → 0< a → 1≤Ex)(tp:0≤T+k+3*i)(ro : -π₀-1+e≤4*R)(al:b=1 → a=1 → k= -2 → 0≤ R)(ag:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)(ai:k%2=0)(pay:R+T-(R+T)%2≤ v) :
  0≤6*k+3*a-(a%2)+20*i-2*b+4*v:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have q:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ad:=p.wronskian
 have hq:=p.second_wronskian
 have s:=p.denominator
 have hp:=p.quartic
 have n:=p.fourth
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have r:0≤ y∧y≤1:=by have:=p.source;clear*-this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;clear*-this;omega
 have fac:a+h=4*d+3*y:=by clear*-hf ho;omega
 have fee:a≤4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -i≤ d:=by clear*-fee ha hi r;omega
 have t:m-2*i≤ k:=by clear*-kd;omega
 have z:a%2≤ a:=by clear*-ha;omega
 have rl : -m-2*i-2*a≤4*R:=by clear*-pl hu q;omega
 have h4:0< Z → 4*Z≤π₀+1-y:=by
  intro ae
  have:=(pc ae).2
  clear*-this n s r;omega
 have ah:4*Z≤π₀+1-y:=by
  by_cases s:0< Z
  ·exact h4 s
  ·clear*-s hp r ha hi;omega
 have sq:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-q hh hp;omega
 rcases sq with light|heavy
 ·have w : -2*π₀-2≤4*v:=by clear*-n ro hi pay;omega
  clear*-light w q t ha z hi f n ro pay boost
  by_cases c:1≤ m
  ·omega
  by_cases aa:2≤ a
  ·omega
  interval_cases a<;>rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have tt : -m-i≤T:=by clear*-heavy n hi;omega
 have w : -5*m-6*i-2*a-4≤4*v:=by clear*-tt rl pay;omega
 by_contra! neg
 have cut:m≤3:=by clear*-w neg t f ha z;omega
 have ac:m=0∨m=2:=by clear*-w neg kd f ha z cut q;omega
 obtain c|c:=ac
 ·have aa:a=0:=by clear*-hp heavy c hi ha;omega
  clear*-tt pay aa c rl hi t f neg boost
  rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have ab:a=1∧i=0∧R= -1:=by
  clear*-tt pay c rl hi t f neg ha boost
  rcases (show i=0∨i=1 by omega) with x|x<;>omega
 have st:θ=1:=by clear*-pl hu ab c;omega
 clear*-bo ab st ad hq g0 ho r c fee
 omega
