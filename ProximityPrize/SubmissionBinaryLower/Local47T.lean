import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma gbv (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (we:e=1->y=(if 0<g then 1 else 0))
  (wd:l<=2*Z-o) (wq:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wn:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wo:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wp:b=1->a=1->k= -2->0<=R)
  (W:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (w:(k+2*a)%4=0) (K:(R-T)%4=0) (go:(g-zd)%4=0)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=o+2*g-l-2*a-4*R)
  (lc:T-ψ%2<=v) (lv:T+ξ-ξ%2-ψ<=v):
  0<=3*k-l-2*Z+a+4*d-2*o+9*i+zd:=by
 subst G j
 have E:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have P:=p.second_factor
 have L:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have D:=p.wronskian
 have hq:=p.second_wronskian
 have J:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have C:0<=y/\y<=1:=by have:=p.source;omega
 have B:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have wi:a+h=4*d+3*y:=by clear*-hf P;omega
 have A:a<=4*d+3*y+i:=by clear*-wi hh;omega
 have O: -i<=d:=by clear*-A E B C;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-E;omega
 have wh:a%2<=d+y+i:=by clear*-A E B C;omega
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu L;omega
 have h4:0< Z->4*Z≤π₀+1-y:=by
  intro M
  have:=(pc M).2
  clear*-this ft J C;omega
 have t:4*Z≤π₀+1-y:=by
  by_cases q:0< Z
  ·exact h4 q
  ·clear*-hp E B C q;omega
 have sq:π₀<=2*m+a+3*i∨π₀=4*m+4*i-e:=by clear*-L hh hp;omega
 have k2:k%2=0:=by clear*-w;omega
 have wg:3*k-4*Z+a+2*d-y+9*i+zd<=3*k-l-2*Z+a+4*d-2*o+9*i+zd:=by
  clear*-wd P;omega
 by_contra! wf
 have r:3*k-4*Z+a+2*d-y+9*i+zd<0:=wg.trans_lt wf
 have U:3*k-l-2*Z+a-2*y+9*i+zd<0:=by clear*-wf P;omega
 have wa:m+a<=5\/l<=2*m-θ+2*i:=by
  clear*-sq U t hl kk B L C E J
  omega
 rcases sq with S|s
 ·have f:m<=2/\k+2*i=m/\d<=1:=by
   clear*-r kk k2 t S B C J O L
   omega
  clear*-f U r kk t S B C J A O L E g0 D P hq bo pc ft hl w ye K go
  have le:=f.1
  interval_cases m <;> first | omega | grind (liaSteps:=6800) (splits:=40) -ring
 have wb:Z=0\/Z≤ -R\/Z≤ -g-T:=by
  by_cases M:0< Z
  ·have:=(pc M).1
   clear*-this J;omega
  ·clear*-z0 M;omega
 have N: -m-i<=T:=by clear*-s ft B;omega
 have zz:Z<=m+i:=by clear*-s t B C;omega
 have x:3*m<=4*d+2*y+4*g ∨
   m+y+i-a<=4*g\/m+(m+1)/2+e<=6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear*-this W D hq P
   by_cases M:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear*-up D P;omega
 have f:a<=5/\d<=5/\k+2*i<=m+2:=by
  clear*-r kk zz N wb x rl B C O E L bs g0 J A t s
  omega
 have c:k+2*i=m/\m+i-g-2<=Z:=by
  clear*-r kk zz N wb x rl B C O E L bs g0 J A t s w f
  omega
 have I:(o+2*zd-l-2*a)%4=0:=by clear*-ye go;omega
 have nt:0< Z:=by
  by_contra! wl
  have h1:Z=0/\y=1/\i=0/\m=0/\a=0/\zd=0/\d=0:=by
   clear*-wl r c E L O C B J;omega
  clear*-h1 U wd P I c;omega
 rcases wb with z|zr|zt
 ·omega
 ·have m5:m<=5:=by
   clear*-r zr c E L O C B J rl f;omega
  clear*-nt zr m5 r U wa c f B C A O E L g0 D P hq bo pc ft hl w ye K go J pl po t s N zz x rl I
  interval_cases m <;> first | omega | grind (liaSteps:=6800) (splits:=40) -ring
 have u:4*g+a+2*d-y-i+zd< m:=by clear*-zt r c N;omega
 have n:m-4*g<=5/\zd<=4:=by
  clear*-u f x B C O E J A g0 L
  omega
 have cases:m=4*g-2\/m=4*g\/m=4*g+2\/m=4*g+4:=by
  clear*-u n w c B C O E J;omega
 have F:3*m+a+2*d-y+3*i+zd+4*g+4*T<0:=by
  clear*-r c zt;omega
 by_cases V:θ-m<(m+1)/2
 ·have eq:=po V
  have wm:m+y+i-a<=4*g\/m+(m+1)/2+e<=6*g+2*d+1:=by
   clear*-eq W D hq P
   by_cases M:0≤θ-(m+1)/2-a-e+i<;>omega
  have wc:(2*d+y+2*zd-m-i-a-2*T)%8=0:=by
   clear*-eq K go P D;omega
  clear*-cases u n F N wm B C O E J A w c wc go nt L g0
  rcases cases with eq|eq|eq|eq<;>subst m<;>first | omega | grind (liaSteps:=3400) -ring
 have sm:m<=6:=by
  clear*-V u B C E J P D O f
  omega
 clear*-V sm cases u n F N zt r U wa c f B C A O E L g0 D P hq bo pc ft hl w ye K go J pl t s rl I nt wd
 have wk:m % 2= 0:= by clear*-cases;omega
 have wj:g= 0\/g= 1\/g= 2:= by clear*-cases sm g0 u n;omega
 subst s
 rcases(show m=0\/m=2\/m=4\/m=6 by clear*-L sm wk;omega) with rfl|rfl|rfl|rfl <;>
  rcases wj with rfl|rfl|rfl <;>
  first | omega |
   (rcases(show (i=0/\e=0)\/(i=0/\e=1)\/(i=1/\e=1) by clear*-B;omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    (have hk:k= _:= eq_sub_of_add_eq c.1;subst hk;omega))
