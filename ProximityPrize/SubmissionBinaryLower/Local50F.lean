import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem SSY (hm:0≤m) (hi:0≤ i∧i≤e∧e≤1) (ha:0≤a)
  (hy:0≤y∧y≤1) (MO:a≤4*d+3*y+i) (bs:0≤b∧b≤ i) (hz:0≤zd)
  (hn:0≤H) (hc:H+i≤1) (even:(k+2*a)%4=0)
  (kd:2*((m+1)/2)-2*i≤k)
  (EJf:m=0→ -a-3*i-1+e≤4*R) (rl: -m-2*i-2*a≤4*R)
  (one:b=1→a=1→k= -2→0≤R) (Ov:b=1→(a=0∨0<m)→m+1≤k+2*i)
  (br:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0)
  (AKY:(k+4*H-2*a-4*R)%8=0) (Aap:(o+2*g-l-2*a-4*R)%8=0)
  (go:(g-zd)%4=0) (ho:o=2*d+y) (eq:l=2*Z-o)
  (h:Z≤ -(zd+R)) (pos:0<Z)
  (rate:4*Z≤2*m+a+3*i+1-y∨Z≤m+i):False:=by
 let D:=k+2*i-m
 let w:= -R-Z-zd
 have H0:0≤ w:=by unfold w;clear * - h;omega
 have cd:0≤ D:=by unfold D;clear * - kd;omega
 have hb:b=1→(a=0∨0< m)→1≤ D:=by unfold D;clear * - Ov;omega
 have pd: -i≤d:=OE MO hi hy ha
 have K4:a%2≤a:=OB ha
 have CXK:48*(D-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0∨
   12*(D-b)+i+a+3*d-2*y-2*(a%2)+5*w+6*zd+H<0:=by
  unfold D w
  clear * - rate br rl
  rcases rate with x|x
  ·left;omega
  ·right;omega
 have no:(D-b<0∧b=1∧D=0∧i=1∧m=0∧k= -2∧H=0)∨b≤D:=by
  by_cases q:b≤D
  ·exact .inr q
  ·left
   have bt:b=1:=OE q cd bs hi
   have mt:m=0:=by clear * - q cd bs hi hm hb bt;omega
   unfold D at q cd ⊢
   clear * - q cd bs hi mt hc hn;omega
 rcases no with ⟨neg,b1,d0,i1,m0,k2,h0⟩|ok
 ·have cr: -a-3≤4*R:=by have v:=EJf m0;clear * - v i1 hi;omega
  have ban:3≤a:=by
   clear * - ha i1 m0 k2 even one b1 pos hz h;omega
  have DUK:3+a+6*d-4*y-4*(a%2)+30*w+32*zd<24:=by
   unfold w;clear * - cr br m0 k2 i1 b1 h0;omega
  have small:a≤13∧zd=0∧R= -Z:=by
   unfold w at DUK H0
   clear * - DUK ban hz H0 hy MO i1;omega
  obtain ⟨le,u0,r0⟩:=small
  have ACC:a=9∧Z=3:=by
   clear * - br cr k2 h0 r0 u0 b1 i1 ban le MO hy pos AKY even
   grind (liaSteps:=700) -ring
  clear * - ACC eq ho Aap go u0 r0 br k2 i1 b1 h0 MO hy
  omega
 ·rcases CXK with lo|lo
  ·have data:D=b∧m≤1∧a≤12∧zd≤5:=by
    clear * - lo ok hm hi ha hy MO hn hz
    grind (liaSteps:=700) -ring
   unfold D at data
   have cases:(m=0∧i=0∧b=0∧k=0)∨(m=0∧i=1∧b=0∧k= -2)∨
     (m=1∧i=1∧b=1∧k=0):=by
    clear * - data even kd hm hi bs
    grind (liaSteps:=500) -ring
   clear * - cases data hm hi ha hy MO bs hn hc even kd EJf rl br h pos rate hz eq Aap go ho
   rcases cases with c|c|c
   ·clear * - c data hi ha hy MO hn even EJf rl br h pos rate hz
    grind (liaSteps:=1000) -ring
   ·have ACC:a=1∧y=1∧Z=1∧R= -1∧zd=0:=by
     clear * - c data hi ha hy MO hn even EJf rl br h pos rate hz
     grind (liaSteps:=1000) -ring
    exact OF ACC eq Aap go ho
   ·clear * - c data hi ha hy MO hn even rl br h pos rate hz
    grind (liaSteps:=1000) -ring
  ·have d0:b=D∧w=0∧zd=0∧a≤5:=by
    clear * - lo hm ok H0 hz ha MO pd hi hy hn K4
    grind (liaSteps:=500) -ring
   have ze:Z= -R∧zd=0∧k=b-2*i+m:=by
    unfold D w at d0;clear * - d0;omega
   have bound:m≤3:=by
    clear * - ze br rl h ha MO hy hn K4 hi hz d0;omega
   have AD1:2*o+2*Z-2*a=8*((o+Z-a)/4):=by
    exact OF ze Aap ho eq go
   obtain ⟨_,_,_,small⟩:=d0
   clear * - bound small ze hm hi ha hy MO bs hn hc even kd EJf rl br AKY ho pos AD1
   by_cases mm:m=0
   ·by_cases it:i=0<;>grind (liaSteps:=900) -ring
   by_cases it:i=0
   ·grind (liaSteps:=900) -ring
   clear * - bound small ze hm hi ha hy MO bs hn even kd rl br pos mm it
   have mi:m=1:=by grind (liaSteps:=800) -ring
   have a4:a=0∨a=2∨a=4:=by clear * - small ze mi it hi bs kd even ha;omega
   rcases a4 with u|u|u<;>grind (liaSteps:=800) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
section
variable {r s D u:ℤ}
theorem SLP (ha:0≤a) (MO:a≤4*d+3*y+i) (hi:0≤ i∧i≤e∧e≤1)
  (hy:0≤y∧y≤1) (bs:0≤b∧b≤ i) (Ov:b=1→0<D)
  (MG:r≤a-y-i∨3*r≤4*d+2-2*e)
  (se:0≤s∧s≤3) (du:0≤D∧0≤u) (even:(r+D-2*i+2*a)%4=0)
  (flat:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (pm:a+e-i<r+4*s→(a+e-i-r)%2=0)
  (node:e=1→y=0→s=0∧0<r)
  (hH:0≤H∧H+i≤1) (AKY:(3*r+D+4*H-4*d-2*y)%8=0)
  (XC:24*D-9*r+30*u+7*a+12*d-y-4*(a%2)-3*i-24*b+2*s+2*H<0):
  False:=by
 have blo: -i≤d:=OE ha MO hy hi
 have ss:s=0∨s=1∨s=2∨s=3:=OB se
 have apr:a%2≤a:=OB ha
 have db:b≤D:=OE hi du bs Ov
 rcases MG with h|h
 ·have Kw:d≤1∧a≤8∧u=0∧D=b∧ -2≤r∧r≤8:=by
   clear * - ha MO hi hy bs du h XC blo apr se hH db; omega
  clear * - Kw h XC hi hy bs MO ha se hH even flat pm node AKY ss blo
  by_cases ii:i=0<;>by_cases yy:y=0<;>
   first | grind (liaSteps:=1400) -ring | interval_cases d<;>grind (liaSteps:=1900) -ring
 ·have Kw:a≤1∧D=b∧u=0∧ -2≤4*d-3*r∧4*d-3*r≤2:=by
   clear * - ha hi hy bs du h XC apr se db hH; omega
  have p:(a+e-i-r)%2=0∨r+4*s≤a+e-i:=by
   by_cases lt:a+e-i<r+4*s
   ·exact Or.inl (pm lt)
   ·exact Or.inr (le_of_not_gt lt)
  clear pm
  by_cases ii:i=0<;>by_cases yy:y=0<;>
   first | grind (liaSteps:=1800) -ring | rcases ss with ns|ns|ns|ns<;>grind (liaSteps:=2400) -ring
end
section
theorem Iml (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→(a=0∨0<m)→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (AKY:(k+4*H-2*a-4*R)%8=0) (Aap:(o+2*g-l-2*a-4*R)%8=0)
  (Qw:0<Z→l=2*Z-o):
  0≤12*k-l-13*Z+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H:=by
 subst G j
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤y∧y≤1:=by have:=p.source;omega
 have hi:0≤ i∧i≤e∧e≤1:=by have:=p.site;omega
 have ho:=p.Zd
 have hf:=p.factor
 have hθ:=p.tX
 have AJO (AVB:θ-m<(m+1)/2):
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have OJ:=p.polar AVB
  refine ⟨OJ,?_⟩
  have hq:=p.ADu
  clear * - hq WW OJ hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    exact OB pos
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=OB pos
   rw[c] at WW
   omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a≤4*d+3*y+i:=OC fac hh
 have dd: -2*i≤2*d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have pl:=p.AEc
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have low:0≤k+2*i-m:=OB kk
 have hz:=p.Px
 have apr:a%2≤a:=OB ha
 have AQr: -i≤o:=OF MO hy ho hi ha
 by_contra! KG
 have br:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0:=by
  exact OD KG rel ho
 have gv:g%4≤zd:=OC go hz
 have yi:e=1→(y=0∧g=0)∨(y=1∧0<g):=by
  intro he
  have:=AcL he
  clear * - this g0
  split at this<;>omega
 have pos:0<Z:=by
  by_contra! h
  have H86:m=0∧k=0∧i=0∧a=0∧y=1∧d=0∧R=0∧Z=0∧zd≤1:=by
   clear * - br hm kk ha dd hi bs apr even Ov MO hy rl hz hn one kd h
   grind (liaSteps:=1200) -ring
  clear * - H86 rel KG ho go Aap bs hz hn
  omega
 have hp:=p.Uu
 have ft:=p.mX
 obtain ⟨h1,h2⟩:=p.AFy pos
 have h4:4*Z≤KZ+1-y:=OE h2 ft hz hy
 have cc:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hp hm hh
 have EJf (mm:m=0): -a-3*i-1+e≤4*R:=by
  exact OG ro hp mm hi hh ha
 have AE6:=p.ALS
 have eq:=Qw pos
 have right:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   have rate:4*Z≤2*m+a+3*i+1-y∨Z≤m+i:=OE cc h4 hi hy
   exact SSY hm hi ha hy MO bs hz hn hc even kd EJf rl one Ov br AKY Aap go ho eq h pos rate
  ·clear * - h; omega
 have small:m=0→ -i≤T→False:=by
  intro m0 tl
  have hot:i=1∧e=1∧Z=1∧g=0∧y=0∧T= -1:=by
   clear * - right m0 tl hi g0 yi pos; by_cases eq:i=1<;>omega
  clear * - hot br low bs ha MO one even flat Ov rl hn hz m0
  grind (liaSteps:=1100) -ring
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=OC h4 aa
  have full:4*m+4*i-e≤2*m+a+3*i:=OC aa hp
  have Kw:m=0∧k= -2∧i=1:=by
   have AHd:48*(k+2*i-m-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0:=by
    exact OD br c4 rl
   have m0:m=0:=by
    by_contra mn
    have db:b≤ k+2*i-m:=by clear * - Ov mn hm hi bs low; grind -ring
    clear * - AHd db mn hm hi bs MO full kd hy hz hn ha
    grind (liaSteps:=700) -ring
   have K7:=EJf m0
   have w:48*k+2*a+12*d+7*y-18+3*e+102*i-48*b-8*(a%2)<0:=by
    exact OG K7 c4 br m0 hz hn
   have kc:k≤0:=OG w hi bs MO hy ha
   have ke:k=0∨k= -2∧i=1:=OF kc hi even kd m0
   rcases ke with ke|ke
   ·have ae:a%2=0:=OC ke even
    have i0:i=0:=by clear * - ke ae w hi bs MO hy ha; omega
    have ad:4≤ a∧1≤ d:=by clear * - i0 m0 ae pos c4 MO hy; omega
    clear * - i0 ad w ke ae hi bs hy; omega
   ·exact ⟨m0,ke⟩
  exact small Kw.1 (OC tp Kw)
 ·have hg0:Z≤m+i:=OE h4 mm hi hy
  have tl: -m-i≤T:=OD mm ft hi
  have hg:Z+g≤m+i:=OC right tl
  by_cases AVB:θ-m<(m+1)/2
  ·obtain ⟨pp,MG⟩:=AJO AVB
   have m0:0<m:=OC hu AVB
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1→0<D:=by
    intro h
    have h1:=Ov h (.inr m0)
    unfold D; clear * - h1; omega
   have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - MG; omega
   have se:0≤ s∧s≤3:=by unfold s; clear * - g; omega
   have du:0≤ D∧0≤ u:=by unfold D u; clear * - low tl; omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u; clear * - pp flat ho hθ; omega
   have pm:a+e-i<r+4*s→(a+e-i-r)%2=0:=by
    have sg:4*s≤4*g:=by unfold s; clear * - g0; omega
    intro lt
    have h:=AE6 m0 (by unfold r at lt; clear * - sg lt; omega)
    unfold r; clear * - h; omega
   have nd:e=1→y=0→s=0∧0<r:=by
    intro ee yy
    have z:g=0:=by have:=AcL ee; clear * - this yy g0; split at this<;>omega
    unfold r s; clear * - z m0; omega
   have an:(3*r+D+4*H-4*d-2*y)%8=0:=by
    unfold r D; clear * - pp AKY hθ ho; omega
   apply SLP ha MO hi hy bs bt cu se du ev fl pm nd ⟨hn,hc⟩ an
   unfold r s D u; clear * - br gv right pp ho hθ; omega
  ·have r0:(m+1)/2-i≤a+2*R:=OC pl AVB
   have m0:0<m:=by
    by_contra! z
    exact small (OC z hm) (OC z tl)
   have np:b≤ k+2*i-m:=by clear * - Ov hi bs m0 low; by_cases bb:b=1<;>omega
   have nn:24*g+7*a-7*y-4*(a%2)-3*i-24*b+2*zd+24*(k+2*i-m)+2*H<0:=by
    exact OG hg hθ ho AVB r0 br
   have Kw:g=0∧a≤1∧k+2*i-m=b∧Z=m+i∧T= -m-i:=by
    clear * - nn hg right tl hm hi ha hy ho hθ AVB r0 br g0 pos np hn hz
    omega
   have par:(y+m+i-a)%2=0:=by
    exact OF Kw ho flat Aap eq
   have ACC:y=1∧a=1∧e=0∧i=0∧b=0∧m%2=0:=by
    have pm:=AE6 m0
    clear * - nn Kw hi hy ha bs even par yi hz hn m0 pm
    grind (liaSteps:=700) -ring
   have Itd:=AE6 m0 (OC ACC m0)
   exact OC ACC Itd
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
private theorem K5 (MO:a≤4*d+3*y+i) (hi:0≤ i∧i≤e∧e≤1)
  (hy:0≤y∧y≤1) (hm:0≤m) (hn:0≤H)
  (kk:m-2*i≤k) (even:(k+2*a)%4=0)
  (At3:4*Z≤2*m+a+3*i+1-y)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have Kw:3*m+9*(k+2*i-m)<3*(a%2)+3-3*i:=by omega
 have mz:m=0∧k= -2*i:=OF Kw kk hi hm even
 have ev:(a+3*i)%2=0:=OC even mz
 have b1:4*Z≤a+3*i:=OE At3 ev mz hy
 have aa:a%2=i:=OC ev hi
 have tt:(a+3*i)%4=0:=by
  clear * - ba hi MO hy b1 mz aa hn
  by_contra nx
  have:=show 4*Z+1≤a+3*i by omega
  omega
 have hh:a≤4*d+i:=OD MO hy tt
 exact OG ba b1 aa hh hn mz
private theorem K9 (ha:0≤a) (MO:a≤4*d+3*y+i) (hi:0≤ i∧i≤e∧e≤1)
  (hy:0≤y∧y≤1) (hm:0≤m) (hn:0≤H)
  (kk:m-2*i≤k) (even:(k+2*a)%4=0)
  (z:Z≤m+i) (zr:Z≤ -R) (rl: -m-2*i-2*a≤4*R)
  (AKY:(k+4*H-2*a-4*R)%8=0)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have Kw:4*d-3*(a%2)+3*i+9*(k+2*i-m)+3*H<0:=OE z zr rl ba
 have dn:0≤d:=by
  by_contra! h
  have:a=0∧i=1:=OF ha MO hy hi h
  clear * - this MO hm kk hn hy ba zr rl;omega
 have eq:d=0∧a%2=1∧i=0∧H=0∧k=m:=OF Kw kk hi hn dn
 have km:m=2∧a=3:=by clear * - eq kk even ba MO hy hm ha zr rl;omega
 exact OG eq km AKY ba zr rl
private theorem Kj (ha:0≤a) (MO:a≤4*d+3*y+i) (hi:0≤ i∧i≤e∧e≤1)
  (hy:0≤y∧y≤1) (hm:0≤m) (hn:0≤H)
  (kk:m-2*i≤k) (even:(k+2*a)%4=0)
  (pe:0<m→a+e-i<m→(a+e-i-m)%2=0)
  (AKY:(k+4*H-2*a-4*R)%8=0)
  (hg:Z+g≤m+i)
  (MG:((m-4*g≤a-y-i)∧2*R=2*d+y+2*g-m-i-a)∨3*(m-4*g)≤4*d+2-2*e)
  (ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have nn:9*(k+2*i-m)-3*(m-4*g)+2*a+4*d-3*(a%2)+i+3*H<0:=OC ba hg
 rcases MG with ⟨le,eq⟩|le
 ·have eq1:i=0∧a%2=1∧H=0∧k=m∧m-4*g=a-y:=
   by clear * - le nn kk hi MO hn;omega
  have eq2:y=1∧a=4*d+3:=OG le nn eq1 even MO hy
  exact OE AKY eq1 eq2 eq
 ·have eq1:i=0∧H=0∧k=m∧a=1∧e=0∧3*(m-4*g)=4*d+2:=by
   clear * - le nn kk hi ha hn even
   have low:k=m-2*i∧H=0∧a≤1:=by omega
   by_cases z:a=0<;>by_cases q:i=0<;>omega
  have mm:2≤m:=OD hm eq1 even
  have:=pe (by omega) (by omega)
  exact OD this eq1 even
theorem FpP (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (AKY:(k+4*H-2*a-4*R)%8=0) (Aap:(o+2*g-l-2*a-4*R)%8=0)
  (Qw:0<Z→l=2*Z-o):
  0≤9*k-l-10*Z+2*a+4*d-o-3*(a%2)+31*i+3*H:=by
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;clear * - this;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a≤4*d+3*y+i:=OC fac hh
 have dd: -i≤d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have AQr:a%2≤d+y+i:=OE MO ha hi hy
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 have AD1:4*Z≤KZ+1-y:=by
  by_cases hz:0<Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 by_contra! KG
 have ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0:=by
  exact OC KG rel
 have sq:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hm hh hp
 rcases sq with At3|AVB
 ·exact K5 MO hi hy hm hn kk even (OC AD1 At3) ba
 have tt: -m-i≤T:=OD ft AVB hi
 have hz0:Z≤m+i:=OE AD1 AVB hi hy
 have pos:0<Z:=by
  clear * - ba kk ha hm hi hn MO hy dd even
  by_cases ii:i=0<;>by_cases aa:a=1<;>omega
 have hg:Z+g≤m+i:=by
  rcases le_max_iff.mp (pc pos).1 with h|h
  ·exact (K9 ha MO hi hy hm hn kk even hz0 (OC h hz) rl AKY ba).elim
  ·clear * - h tt; omega
 apply Kj ha MO hi hy hm hn kk even pe AKY hg _ ba
 by_cases q:θ-m<(m+1)/2
 ·have eq:=po q
  clear * - WW hq hθ ho eq
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    exact OB pos
   omega
  ·left;omega
 ·right
  have eg:e=1→y=1→0<g:=by
   intro ee yy
   have:=AcL ee
   clear * - this yy;split at this<;>omega
  clear * - eg hi hy ho hθ g0 q
  by_cases ee:e=1<;>by_cases yy:y=1<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem GZB (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→(a=0∨0<m)→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (AKY:(k+4*H-2*a-4*R)%8=0) (Aap:(o+2*g-l-2*a-4*R)%8=0)
  (Qw:0<Z→l=2*Z-o):
  0≤17*k-l-20*Z+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H:=by
 have yL:=Iml p g0 gg yy bs AcL rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go AKY Aap Qw
 have AAo:=FpP p g0 gg yy bs AcL rel par z0 (fun u v=>Ov u (.inl v)) AYf hn hc ex hex site tp ro one WW even flat go AKY Aap Qw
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
 have hy:0≤ y∧y≤1:=by have:=p.source; clear * - this;omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; clear * - this;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a≤4*d+3*y+i:=OC fac hh
 have dd: -i≤d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 have AD1:4*Z≤KZ+1-y:=by
  by_cases hz:0<Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 by_contra! neg
 have KG:17*k-22*Z+5*a+6*d-2*y-3*(a%2)+56*i-8*b+zd+2*R+4*H<0:=by
  exact OD neg rel ho
 have pos:0<Z:=by
  by_contra! z1
  have low:k=m∧m=0∧i=0∧d=0∧a=0∧R=0∧zd≤1∧y=1:=by
   clear * - z1 z0 KG rl kk bs hy hi hz hn ha az MO hm even;omega
  clear * - z1 z0 low go Aap ho neg rel bs hz hn
  omega
 have lz:=Qw pos
 have L5:8*k-10*Z+3*a+2*d-2*y+25*i-8*b+zd+2*R+H<0:=by
  exact OD neg AAo ho
 have od:a%2≤1:=by omega
 have step:m+b≤k+2*i∨m=0:=OF hm hi bs Ov kk
 have sq:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hm hh hp
 by_cases At3:KZ≤2*m+a+3*i
 ·have mz:m=0∧k= -2*i:=by
   have Kw:34*(k-m+2*i)+10*m+4*d+6*i-16*b+y+e<18:=by
    clear * - KG ro AD1 At3 MO hz hn od;omega
   clear * - Kw kk step hm bs hi hy dd even;omega
  have ev:a%2=i∧(a+3*i)%2=0:=OD even mz hi
  have K2:4*Z=a+3*i:=by
   have ce:4*Z≤a+3*i:=OF At3 AD1 mz hy ev
   by_contra ne
   have AYf:4*Z+2≤a+3*i:=OD ne ce ev
   have dn:d≥0:=OF pos AYf MO hi hy
   clear * - AYf dn KG ro At3 mz ev hz hn bs hi hy MO;omega
  have K3: -Z≤R∧ -Z≤T:=OG K2 At3 mz ro ft hi
  have dd0:Z≤d+i:=OD K2 MO hy
  have il:i=1∧H=0:=by
   clear * - K2 pos dd0 mz ev K3 KG hz hn hi bs hy hc;omega
  have cp:g%4=0∧(R+Z)%4=0:=by
   have:=(pc pos).1
   exact OG this flat go K3 g0 hz
  have congr:Z%2=1∧y=0∧(2*d+Z+3)%4=0:=by
   clear * - K2 il mz cp Aap AKY hy ho lz;omega
  have b1:b=1:=by clear * - congr KG il mz ev K2 dd0 K3 cp hz pos bs;omega
  have rr:R= -Z∧d≤3:=by
   clear * - congr KG il mz ev K2 dd0 K3 cp hz pos b1;omega
  have dn:0≤d:=OD dd0 il pos
  clear * - rr congr il mz ev K2 dd0 pos KG hz yL ho lz b1 dn
  have du:=rr.2
  interval_cases d<;>omega
 have AVB:=sq.resolve_left At3
 have tt: -m-i≤T:=OD AVB ft hi
 have zz:Z≤m+i:=OE AVB AD1 hi hy
 have pm:0<m:=OF At3 AVB hm hi ha
 have sk:=step.resolve_right (ne_of_gt pm)
 have hg:Z+g≤m+i:=by
  rcases le_max_iff.mp (pc pos).1 with r|r
  ·have br:m+28*(m+i-Z)+6*i+18*b+34*(k-m+2*i-b)+5*(4*R+m+2*i+2*a)+
      12*d+18*zd+8*H<10:=by
    exact OE KG r od hy
   have n:0≤d:=by
    by_contra! h
    have a0:a=0:=OF MO ha h hi hy
    clear * - a0 br zz sk dd hz hn rl hi bs pm r pos h
    omega
   have fix:d=0∧Z=m+i∧H=0∧k=m-2*i∧zd=0∧4*R+m+2*i+2*a≤1∧a≤3+i:=by
    clear * - br zz sk hz hn rl hi bs pm n MO hy even
    omega
   have eq:m=2∧R= -m-i∧a=3+i:=by
    exact OG fix r pm rl even hi
   exact OD eq fix AKY
  ·clear * - r tt;omega
 let w:=4*R+m+2*i+2*a
 have wn:0≤ w:=by unfold w;clear * - rl;omega
 have pr:(2*m≤w∧3*m≤4*d+2*y+4*g)∨4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  ·have eq:=po q
   right; clear * - eq hθ ho;omega
  ·left;clear * - q pl ho hθ;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i≤0∨2*y-8*g-w+2*m+2*e-2≤0:=by
  unfold w
  clear * - WW hq hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    exact OB pos
   omega
  ·left;omega
 have K8:0≤12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H:=by
  exact OD lz yL ho
 have pr2:0≤9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H:=by
  exact OC lz AAo
 have O1:4+4*d+4*g+2*(a%2)≤m+2*a+w:=by
  unfold w
  clear * - pr2 K8 KG hg sk hn bs
  omega
 have Kw:34*(k-m+2*i-b)+44*(m+i-g-Z)+18*b+44*g+8*a+12*d+w<
    11*m+2*i+4*y+6*(a%2):=by
  unfold w
  clear * - KG hz hn
  omega
 rcases pr with small|eqm
 ·have eq:k=m-2*i∧g=0∧Z=m+i∧a≤1:=by
   clear * - Kw small sk hg ha az bs hi hy g0
   by_cases aa:2≤a<;>omega
  have y1:y=1:=by
   clear * - eq Kw O1 small sk hi hy ha bs
   omega
  have e0:e=0∧i=0:=by
   by_contra x
   have:=AcL (OC x hi)
   clear * - this y1 eq;split at this<;>omega
  have am:a=1∧m≥2∧m%2=0:=by
   clear * - eq e0 Aap even ho lz y1 pm ha;omega
  have:=pe pm (OC e0 am)
  exact OD this am e0
 rcases sx with small|ZU
 ·have mg:m-4*g≤a-y-i:=OC small eqm
  have lo:y=1∧a=4*d+3+i∧k=m-2*i+b∧Z=m+i-g∧m-4*g=a-y-i∧H=0:=by
   unfold w at eqm
   clear * - L5 eqm mg sk hg MO hz hn hy
   omega
  have K6:0≤3*i+9*b-3*(a%2)∧3*i+9*b-3*(a%2)<1:=by
   unfold w at eqm
   clear * - lo eqm pr2 KG hz
   omega
  exact OE lo K6 bs hi
 ·have ea:a≤1:=by
   clear * - Kw eqm ZU hg sk ha g0 bs hi hy od
   omega
  exact OF ea O1 eqm hy ha
