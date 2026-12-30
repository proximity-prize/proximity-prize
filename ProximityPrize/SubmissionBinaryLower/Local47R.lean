import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
section
variable {r s D u:ℤ}
theorem SLO (ha:0≤a) (MO:a≤4*d+3*y+i) (hi:0≤ i∧i≤e∧e≤1)
  (hy:0≤y∧y≤1) (bs:0≤b∧b≤ i) (Ov:b=1→a=0→0<D)
  (MG:r≤a-y-i∨3*r≤4*d+2-2*e)
  (se:0≤s∧s≤3) (du:0≤D∧0≤u) (even:(r+D-2*i+2*a)%4=0)
  (flat:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (pm:a+e-i<r+4*s→(a+e-i-r)%2=0)
  (node:e=1→y=0→s=0∧0<r)
  (first:s=1→10*D-4*r+14*u+3*a+6*d-a%2-2*b< -2)
  (left:10*D-4*r+14*u+3*a+6*d-a%2-2*b<2*s)
  (right:10*D-4*r+14*u+3*a+6*d-a%2-2*b<2*(4-s)):
  False:=by
 have top:10*D-4*r+14*u+3*a+6*d-a%2-2*b<4:=by
  exact OC left right
 have blo : -i≤d:=by clear * - ha MO hy hi; omega
 have apr:a%2≤a:=OB ha
 have snd:y=0→(i=0∨(s=0∧0<r)):=by
  intro yy
  by_cases h:e=1
  ·exact Or.inr (node h yy)
  ·left; clear * - h hi; omega
 have ss:s=0∨s=1∨s=2∨s=3:=OB se
 clear node
 rcases MG with h|h
 ·have Kw:d≤2∧a≤12∧u=0∧D=0∧ -3≤r∧r≤12:=by
   clear * - ha MO hi hy bs du h top blo apr
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have de:d= -1∨d=0∨d=1∨d=2:=by clear * - Kw blo hi; omega
  clear pm
  rcases ss with ns|ns|ns|ns<;>by_cases yi:y=0<;>by_cases ii:i=0<;>
   rcases de with de|de|de|de<;>grind (liaSteps:=980) -ring
 ·have Kw:d≤12∧a≤1∧u=0∧D=0∧ -3≤r∧r≤18:=by
   clear * - ha MO hi hy bs du h top blo apr
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>omega
  have ZJ:e=0→a=1→ r=2→False:=by
   intro ee aa rr
   have q:=pm (by clear * - ee aa rr hi se; omega)
   clear * - q ee aa rr hi; omega
  have de:d= -1∨d=0∨d=1∨d=2∨3≤d:=OC blo hi
  clear pm
  rcases ss with ns|ns|ns|ns<;>by_cases yi:y=0<;>by_cases ii:i=0<;>
   by_cases aa:a=0<;>first | grind (liaSteps:=1450) -ring | omega
end
theorem Imk (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (KX:g-zd-(g-zd)%4≤v):
  0≤10*k-2*l-10*Z+3*a+6*d-2*o-a%2+34*i-2*b+4*zd+2*v+H:=by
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
 have dd : -2*i≤2*d:=by clear * - MO ha hi hy; omega
 have kk:m-2*i≤k:=OB kd
 have pl:=p.AEc
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=OB kk
 have hz:=p.Px
 have hr:0≤v+2*zd∧g-2≤v+2*zd∧g-g%4≤v+2*zd∧g+g%4-4≤v+2*zd:=by
  clear * - g0 go KX hz
  by_cases q:g%4=3<;>omega
 have apr:a%2≤a:=OB ha
 have AQr : -i≤ o:=by clear * - MO hy ho hi ha; omega
 by_contra! KG
 have br:10*k-14*Z+3*a+6*d-a%2+34*i-2*b<0:=by
  clear * - KG hn hr rel; omega
 have pos:0<Z:=by
  clear * - br hm kk ha dd hi bs apr even Ov MO hy
  by_cases ii:i=0<;>by_cases aa:a=0<;>omega
 have hp:=p.Uu
 have ft:=p.mX
 obtain ⟨h1,h2⟩:=p.AFy pos
 have h4:4*Z≤KZ+1-y:=by clear * - h2 ft hz hy; omega
 have cc:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=by clear * - hp hm hh; omega
 have AE6:=p.ALS
 rcases cc with aa|mm
 ·have c4:4*Z≤2*m+a+3*i+1-y:=OC h4 aa
  clear * - c4 br ha MO hy hi hm kd bs dd low pos even Ov
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>
   by_cases a1:a=1<;>first | grind (liaSteps:=1700) -ring | omega
 ·have hg0:Z≤ m+i:=by clear * - h4 mm hi hy; omega
  have right:Z+g≤ -T:=by
   rcases le_max_iff.mp h1 with h|h
   ·exfalso
    have sl:Z≤ -R:=OC h hz
    have Kw:m≤10∧k+2*i≤12∧o≤10∧a≤20:=by
     clear * - br sl rl low hm hi bs AQr ha MO ho hy apr hg0; omega
    clear * - Kw br sl hg0 rl kd hm hi bs AQr ha MO ho hy apr even one Ov pos
    by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>
     grind (liaSteps:=2600) -ring
   ·clear * - h; omega
  have tl : -m-i≤T:=by clear * - mm ft hi; omega
  have hg:Z+g≤m+i:=OC right tl
  by_cases AVB:θ-m<(m+1)/2
  ·obtain ⟨pp,MG⟩:=AJO AVB
   have m0:0<m:=OC hu AVB
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1→a=0→0<D:=by
    intro h q
    have h1:=Ov h q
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
   have K2:s=1→g+1≤v+2*zd:=by
    unfold s
    clear * - g0 go KX hz
    intro hs
    by_cases zz:zd≤1<;>omega
   apply SLO ha MO hi hy bs bt cu se du ev fl pm nd
   ·intro hs
    have hs1:=K2 hs
    unfold r D u; clear * - KG hn rel hs1 right; omega
   ·unfold r s D u; clear * - KG hn rel hr right; omega
   ·unfold r s D u; clear * - KG hn rel hr right; omega
  ·have r0:(m+1)/2-i≤a+2*R:=OC pl AVB
   have Kw:m≤16∧k+2*i≤18∧a≤8∧g≤6:=by
    clear * - hg low hm bs hi ha hy ho hθ AVB r0 br g0 pos
    by_cases it:i=0<;>by_cases aa:a=0<;>omega
   have yi:i=1→y=1→0<g:=by
    intro ii yt
    have:=AcL (OC hi ii)
    clear * - this yt
    split at this<;>omega
   clear * - yi Kw hg right tl hm bs hi ha hy ho hθ AVB r0 br g0 pos flat even one Ov MO kd rl
   rcases (show (i=0∧e=0∧b=0)∨(i=0∧e=1∧b=0)∨(i=1∧e=1∧b=0)∨(i=1∧e=1∧b=1) by clear * - hi bs; omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
    rcases (show a=0∨1≤a by clear * - ha; omega) with rfl|ha1 <;>
    grind (liaSteps:=4500) -ring
