import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem LYR (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=o+2*g-l-2*a-4*R)
  (lc:T-ψ%2≤v) (lv:T+ξ-ξ%2-ψ≤v):
  0≤3*k-l-2*Z+a+4*d-2*o+9*i+zd:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.Zd
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have hθ:=p.tX
 have hq:=p.ADu
 have hz:=p.Px
 have hp:=p.Uu
 have ft:=p.mX
 have pl:=p.AEc
 have po:=p.polar
 have bo:=p.AJY
 have pc:=p.AFy
 have pe:=p.ALS
 have hy:0≤y∧y≤1:=by have:=p.source;omega
 have hi:0≤ i∧i≤e∧e≤1:=by have:=p.site;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a≤4*d+3*y+i:=OC fac hh
 have dd : -i≤ d:=by clear * - MO ha hi hy; omega
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have AQr:a%2≤ d+y+i:=by clear * - MO ha hi hy; omega
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have base:4*Z≤KZ+1-y:=by
  by_cases q:0<Z
  ·exact h4 q
  ·clear * - hp ha hi hy q; omega
 have sq:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=by clear * - hm hh hp; omega
 have k2:k%2=0:=OB even
 have lean:3*k-4*Z+a+2*d-y+9*i+zd≤3*k-l-2*Z+a+4*d-2*o+9*i+zd:=by
  exact OC rel ho
 by_contra! KG
 have XC:3*k-4*Z+a+2*d-y+9*i+zd<0:=lean.trans_lt KG
 have mid:3*k-l-2*Z+a-2*y+9*i+zd<0:=OC KG ho
 have high:m+a≤5∨l≤2*m-θ+2*i:=by
  clear * - sq mid base hl kk hi hm hy ha hz
  omega
 rcases sq with At3|AVB
 ·have small:m≤2∧k+2*i=m∧d≤1:=by
   clear * - XC kk k2 base At3 hi hy hz dd hm
   omega
  clear * - small mid XC kk base At3 hi hy hz MO dd hm ha g0 hθ ho hq bo pc ft hl even ye flat go
  have le:=small.1
  interval_cases m<;>first | omega | grind (liaSteps:=6800) (splits:=40) -ring
 have alt:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases pos:0<Z
  ·have:=(pc pos).1
   exact OC this hz
  ·clear * - z0 pos;omega
 have tlo : -m-i≤ T:=by clear * - AVB ft hi; omega
 have zz:Z≤ m+i:=by clear * - AVB base hi hy;omega
 have bound:3*m≤4*d+2*y+4*g∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear * - this WW hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear * - up hθ ho; omega
 have small:a≤5∧d≤5∧k+2*i≤m+2:=by
  clear * - XC kk zz tlo alt bound rl hi hy dd ha hm bs g0 hz MO base AVB
  omega
 have AD1:k+2*i=m∧m+i-g-2≤Z:=by
  clear * - XC kk zz tlo alt bound rl hi hy dd ha hm bs g0 hz MO base AVB even small
  omega
 have AKY:(o+2*zd-l-2*a)%4=0:=OC ye go
 have nt:0<Z:=by
  by_contra! hz0
  have h1:Z=0∧y=1∧i=0∧m=0∧a=0∧zd=0∧d=0:=by
   clear * - hz0 XC AD1 ha hm dd hy hi hz;omega
  clear * - h1 mid rel ho AKY AD1;omega
 rcases alt with z|zr|zt
 ·omega
 ·have m5:m≤5:=by
   clear * - XC zr AD1 ha hm dd hy hi hz rl small;omega
  clear * - nt zr m5 XC mid high AD1 small hi hy MO dd ha hm g0 hθ ho hq bo pc ft hl even ye flat go hz pl po base AVB tlo zz bound rl AKY
  interval_cases m<;>first | omega | grind (liaSteps:=6800) (splits:=40) -ring
 have u:4*g+a+2*d-y-i+zd< m:=by clear * - zt XC AD1 tlo;omega
 have n:m-4*g≤5∧zd≤4:=by
  clear * - u small bound hi hy dd ha hz MO g0 hm
  omega
 have cases:m=4*g-2∨m=4*g∨m=4*g+2∨m=4*g+4:=by
  clear * - u n even AD1 hi hy dd ha hz; omega
 have A2o:3*m+a+2*d-y+3*i+zd+4*g+4*T<0:=by
  clear * - XC AD1 zt; omega
 by_cases Wu:θ-m<(m+1)/2
 ·have eq:=po Wu
  have low:m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
   clear * - eq WW hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  have phase:(2*d+y+2*zd-m-i-a-2*T)%8=0:=by
   clear * - eq flat go ho hθ;omega
  clear * - cases u n A2o tlo low hi hy dd ha hz MO even AD1 phase go nt hm g0
  rcases cases with eq|eq|eq|eq<;>subst m<;>first | omega | grind (liaSteps:=3400) -ring
 have sm:m≤6:=by
  clear * - Wu u hi hy ha hz ho hθ dd small
  omega
 clear * - Wu sm cases u n A2o tlo zt XC mid high AD1 small hi hy MO dd ha hm g0 hθ ho hq bo pc ft hl even ye flat go hz pl base AVB rl AKY nt rel
 have hm2:m % 2=0:=OB cases
 have hg2 : g = 0 ∨ g = 1 ∨ g = 2 := by clear * - cases sm g0 u n; omega
 subst AVB
 rcases (show m=0∨m=2∨m=4∨m=6 by clear * - hm sm hm2; omega) with rfl|rfl|rfl|rfl <;>
  rcases hg2 with rfl|rfl|rfl<;>
  first | omega |
   (rcases (show (i=0∧e=0)∨(i=0∧e=1)∨(i=1∧e=1) by clear * - hi; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    (have hk:k=_:=eq_sub_of_add_eq AD1.1;subst hk;omega))
