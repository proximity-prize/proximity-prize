import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
section
theorem Sj7 (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (eq:2*U=R-T) (KX:T+U-U%2≤v):
  0≤3*k-4*Z+2*a+2*d-4*(a%2)+12*i:=by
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
 have dd: -i≤d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have AQr:a%2≤d+y+i:=OE MO ha hi hy
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 have base:4*Z≤KZ+1-y:=by
  by_cases q:0<Z
  ·exact h4 q
  ·clear * - hp ha hi hy q; omega
 have sq:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hm hh hp
 have k2:k%2=0:=OB even
 rcases sq with At3|AVB
 ·clear * - kk k2 even base At3 hi hy az AQr MO dd ha hm
  grind (liaSteps:=2400) -ring
 have alt:Z=0∨Z≤ -R∨Z≤ -g-T:=by
  by_cases pos:0<Z
  ·have:=(pc pos).1
   exact OC this hz
  ·clear * - z0 pos;omega
 rcases alt with z|zr|zt
 ·clear * - z kk k2 even hi hy MO dd ha hm
  grind (liaSteps:=2400) -ring
 ·have zz:4*Z≤m+2*i+2*a:=OC zr rl
  clear * - zz hi hy MO dd ha hm kd even
  grind (liaSteps:=3200) -ring
 have tlo: -m-i≤T:=OD AVB ft hi
 have zz:Z≤m+i-g:=OC tlo zt
 have bound:3*m≤4*d+2*y+4*g∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear * - this WW hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear * - up hθ ho; omega
 by_contra! KG
 have BEI:4*g+2*a+2*d+2*i+1≤m+4*(a%2):=by
  exact OD KG kk zz
 have small:a≤4∧d≤5∧k+2*i≤m+2:=by
  clear * - KG kk zz BEI bound hi hy dd ha hm g0
  grind (liaSteps:=4000) -ring
 clear * - KG base bound zz BEI small hi hy MO dd ha hm kd even pe hθ hq ho po pl ft AVB WW zt g0
 grind (liaSteps:=8500) (splits:=40) -ring
end
section
theorem M4h (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:(k+2*a)%4=0) (eq:2*U=R-T) (KX:T+U-U%2≤v):
  0≤21*k-20*Z+6*a+4*d+68*i-4*b+8*v:=by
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
 have dd: -i≤d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have AQr:a%2≤d+y+i:=OE MO ha hi hy
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 have base:4*Z≤KZ+1-y:=by
  by_cases q:0<Z
  ·exact h4 q
  ·clear * - hp ha hi hy q; omega
 have sq:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hm hh hp
 have k2:k%2=0:=OB even
 have X7:4*R+4*T-8≤8*v:=OC KX eq
 have bt:a=0→b≤k+2*i-m:=OE kk Ov hi bs
 by_contra! KG
 rcases sq with At3|AVB
 ·have EZy:k+2*i=m∧(m=0∨m=2):=by
   clear * - KG kk base ft ro X7 At3 MO hi hy bs k2 hm
   omega
  clear * - KG EZy base ft ro X7 At3 MO hi hy bs ha eq KX even bt
  obtain ⟨eqm,w|w⟩:=EZy<;>subst m<;>rcases (show i=0∨i=1 by clear * - hi; omega) with rfl|rfl <;>
   grind (liaSteps:=3400) -ring
 have tlo: -m-i≤T:=OD AVB ft hi
 have zz:Z≤m+i:=OE AVB base hi hy
 have nz:0<Z:=by
  clear * - KG kk rl X7 tlo hi hy dd ha hm bs k2 ro AVB bt eq KX even
  grind (liaSteps:=2300) -ring
 have alt:Z≤ -R∨Z≤ -g-T:=by
  have:=(pc nz).1
  exact OC this hz
 have bound:3*m≤4*d+2*y+4*g∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear * - this WW hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear * - up hθ ho; omega
 have ru:4*R≥4*d+2*y+4*g-2*m-2*i-2*a∨4*R≥m-2*i-2*a:=by
  clear * - po pl ho hθ
  by_cases up:θ-m<(m+1)/2<;>omega
 have top:k+2*i=m:=by
  clear * - KG kk rl X7 tlo zz alt bound ru hi hy dd ha hm bs k2 g0
  grind (liaSteps:=3500) -ring
 have narrow:0≤a∧a≤6∧ -1≤d∧d≤7:=by
  clear * - KG top rl X7 tlo zz alt bound ru hi hy dd ha hm bs g0 MO even
  grind (liaSteps:=4400) -ring
 have AD1:m+i-1≤Z∧ -m-i≤T∧k%2=0:=by
  clear * - KG top narrow rl X7 tlo zz alt bound ru hi hy dd ha hm bs g0 MO even
  grind (liaSteps:=2800) -ring
 have gf:0≤g∧(g≤1∨Z≤ -R):=by
  exact OD AD1 alt g0
 have ms:m≤14:=by
  clear * - bound narrow AD1 gf rl MO hi hy hm
  grind (liaSteps:=2600) -ring
 clear * - ms KG top narrow X7 tlo zz alt bound ru hi hy MO hm bs g0 even pe eq KX bt WW ho hθ hq po pl base AVB AD1 gf
 obtain ⟨nm,am,dl,dh⟩:=narrow
 have hm0:0≤m:=hm
 have hm2:m % 2=0:=OC top AD1
 subst AVB
 rcases (show m=0∨m=2∨m=4∨m=6∨m=8∨m=10∨m=12∨m=14 by clear * - hm0 ms hm2; omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rcases (show (i=0∧e=0)∨(i=0∧e=1)∨(i=1∧e=1) by clear * - hi; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   (have hk:k=_:=eq_sub_of_add_eq top;subst hk;grind (liaSteps:=3500) (splits:=30) -ring))
end
section
theorem LYQ (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (bs:0≤b∧b≤ i) (AcL:e=1→y=(if 0<g then 1 else 0))
  (rel:l≤2*Z-o) (par:l%2=y) (z0:0≤Z)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k)
  (hn:0≤H) (hc:H+i≤1) (ex:0≤Ex) (hex:H≤Ex) (site:e=1→i=0→0<a→1≤Ex)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (one:b=1→a=1→k= -2→0≤R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (even:k%2=0) (KX:R+T-(R+T)%2≤v):
  0≤12*k-l-6*Z+4*a-o-a%2+40*i-3*b+4*v:=by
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
 have dd: -i≤d:=OE MO ha hi hy
 have kk:m-2*i≤k:=OB kd
 have az:a%2≤a:=OB ha
 have AQr:a%2≤d+y+i:=OE MO ha hi hy
 have rl: -m-2*i-2*a≤4*R:=OD pl hu hm
 have h4:0<Z→4*Z≤KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 have base:4*Z≤KZ+1-y:=by
  by_cases q:0<Z
  ·exact h4 q
  ·clear * - hp ha hi hy q; omega
 have sq:KZ≤2*m+a+3*i∨KZ=4*m+4*i-e:=OD hm hh hp
 have k2:=even
 have X7:4*R+4*T-4≤4*v:=OB KX
 have bt:a=0→b≤k+2*i-m:=OE kk Ov hi bs
 by_contra! lY
 have KG:12*k-8*Z+4*a-a%2+40*i-3*b+4*v<0:=OC lY rel
 rcases sq with At3|AVB
 ·have EZy:k+2*i=m∧(m=0∨m=2):=by
   clear * - KG kk base ft ro X7 At3 MO hi hy bs k2 hm
   omega
  clear * - KG EZy base ft ro X7 At3 MO hi hy bs ha KX even bt tp AYf fac pc hz
  obtain ⟨eqm,w|w⟩:=EZy<;>subst m<;>rcases (show i=0∨i=1 by clear * - hi; omega) with rfl|rfl <;>
   grind (liaSteps:=3400) -ring
 have tlo: -m-i≤T:=OD AVB ft hi
 have zz:Z≤m+i:=OE AVB base hi hy
 have nz:0<Z:=by
  clear * - KG kk rl X7 tlo hi hy dd ha hm bs k2 ro AVB bt KX even tp
  grind (liaSteps:=2300) -ring
 have alt:Z≤ -R∨Z≤ -g-T:=by
  have:=(pc nz).1
  exact OC this hz
 have bound:3*m≤4*d+2*y+4*g∨
   m+y+i-a≤4*g∨m+(m+1)/2+e≤6*g+2*d+1:=by
  by_cases up:θ-m<(m+1)/2
  ·have:=po up
   clear * - this WW hθ hq ho
   by_cases pos:0≤θ-(m+1)/2-a-e+i<;>omega
  ·clear * - up hθ ho; omega
 have ru:4*R≥4*d+2*y+4*g-2*m-2*i-2*a∨4*R≥m-2*i-2*a:=by
  clear * - po pl ho hθ
  by_cases up:θ-m<(m+1)/2<;>omega
 have top:k+2*i=m:=by
  clear * - KG kk rl X7 tlo zz alt bound ru hi hy dd ha hm bs k2 g0 MO
  grind (liaSteps:=3500) -ring
 have narrow:0≤a∧a≤5:=by
  clear * - KG top rl X7 tlo zz alt bound ru hi hy dd ha hm bs g0 MO even
  grind (liaSteps:=4400) -ring
 have gr:4*R≥4*d+4*y-4*g-4*a∨4*R≥2*y-8*g+m-2*a-2:=by
  clear * - bo hθ ho hq
  by_cases h:0<θ-(m+1)/2-a<;>omega
 have AD1:m+i-1≤Z∧m≤10∧k%2=0:=by
  clear * - KG top narrow rl X7 tlo zz alt bound ru hi hy dd ha hm bs g0 MO even gr
  grind (liaSteps:=3400) -ring
 have gf:0≤g∧(g≤1∨Z≤ -R):=by
  exact OE AD1 alt g0 tlo
 clear * - KG top narrow X7 tlo zz alt bound ru hi hy MO hm bs g0 even KX bt ho hθ hq pl base AVB AD1 gf gr pc hz tp ro WW bo
 obtain ⟨nm,am⟩:=narrow
 have hm0:0≤m:=hm
 have hm':m≤10:=AD1.2.1
 have hm2:m % 2=0:=OC top AD1
 rcases (show m=0∨m=2∨m=4∨m=6∨m=8∨m=10 by clear * - hm0 hm' hm2; omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rcases (show i=0∨i=1 by clear * - hi; omega) with rfl|rfl <;> grind (liaSteps:=3500) (splits:=20) -ring)
