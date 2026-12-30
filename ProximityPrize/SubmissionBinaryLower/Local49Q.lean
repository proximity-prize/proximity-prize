import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem O37 (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:k%2=0) (flat:(R+T)%2=0) (KX:g-zd-(g-zd)%2≤v):
  0≤7*k-4*l-2*Z+2*a+4*d-3*o+25*i-3*b+4*zd+2*v:=by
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
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  clear * - this ft hz hy; omega
 have AD1:4*Z≤KZ+1-y:=by
  by_cases hz:0<Z
  ·exact h4 hz
  ·clear * - hz hp hy ha hi;omega
 have budget:0≤2*d+y+i:=by clear * - MO ha hy hi;omega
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
 have sv:0≤4*zd+2*v:=by
  clear * - g0 hz KX
  by_cases small:g+zd≤1<;>omega
 have gv:2*g-2≤4*zd+2*v:=OC KX hz
 by_contra! br
 have neg:7*k-10*Z+2*a+6*d+y+25*i-3*b+4*zd+2*v<0:=by
  exact OD br rel ho
 have pos:0< Z:=by clear * - neg hm kk ha dd hi hy bs sv; omega
 obtain ⟨h1,h2⟩:=p.AFy pos
 have cc:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hp hm hh
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=OC AD1 aa
  have DUK:m+2*d+y≤1:=by clear * - neg sv kk c4 MO hi bs; omega
  clear * - neg c4 hm kd ha MO hy hi bs even Ov sv fac dd hh kk pos DUK
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>
   first | omega | grind (liaSteps:=1200) -ring
 have hg0:Z≤ m+i:=by clear * - AD1 mm hi hy; omega
 have tl: -m-i≤T:=OD mm ft hi
 have gr:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   have Kw:2*a≤2*m+2*i+4*d+3*y-e:=OD mm hp fac
   have DUK:3*m+3*e<7*y:=by clear * - neg h hz rl Kw kk sv bs;omega
   clear * - neg h hz rl hg0 hm kd ha MO hy hi bs even Ov sv dd hh kk pos fac DUK Kw
   by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>
    first | omega | grind (liaSteps:=1200) -ring
  ·clear * - h; omega
 have hg:Z+g≤m+i:=OC gr tl
 by_cases AVB:θ-m<(m+1)/2
 ·obtain ⟨pp,MG⟩:=AJO AVB
  have m0:0<m:=OC hu AVB
  let r:=m-4*g
  let D:=k+2*i-m
  let u:=T+m+i
  have bt:b=1→a=0→0<D:=by
   intro h a0
   have h1:=Ov h a0
   unfold D; clear * - h1; omega
  have cu:r≤ a-y-i∨3*r≤4*d+2-2*e:=by unfold r; clear * - MG; omega
  have du:0≤ D∧0≤ u:=by unfold D u; clear * - kk tl; omega
  let s:=g%2
  have ev:(r+D)%2=0:=by unfold r D; clear * - even; omega
  have fl:(2*s+r+2*d+y+i-a+2*u)%4=0:=by
   unfold s r u; clear * - pp flat ho hθ; omega
  have adj:2*g-2*s≤4*zd+2*v:=by
   unfold s; clear * - KX hz; omega
  have force:7*D-3*r+10*u+2*a+6*d+y+i-3*b-2*s<0:=by
   unfold r D u; clear * - neg gr adj;omega
  have sb:0≤ s∧s≤1:=by unfold s; clear * - g;omega
  have pm:a+e-i<r+4*s→(a+e-i-r)%2=0:=by
   have sg:4*s≤4*g:=by unfold s;clear * - g0;omega
   intro lt
   have h:=p.ALS m0 (by unfold r at lt; clear * - sg lt; omega)
   unfold r; clear * - h; omega
  clear * - force hi ha hy cu MO dd sb ev fl pm bt bs du
  clear_value s r D u
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases ss:s=0<;>
   first | omega | grind (liaSteps:=1200) -ring
 ·clear * - neg hg hm kd ha MO hy hi bs AVB sv hθ ho g0 kk Ov even pos
  grind (liaSteps:=1600) -ring
