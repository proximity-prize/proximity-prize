import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
section
variable {r s:ℤ}
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
section
end
section
end
section
theorem DFG (p:Rows) (yy:y=j) (gg:G=g) (g0:0≤g)
  (rel:l≤2*Z-o) (par:l%2=y) (even:(k+2*a)%4=0) (tp:0≤T+k+3*i)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (node:e=1→y=(if 0<g then 1 else 0))
  (flat:(R-T)%4=0) (go:(g-zd)%4=0) (H ξ ψ:ℤ) (hn:0≤H) (hc:H+i≤1)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=θ-l-2*a-4*R)
  (lc:T-ψ%2≤v) (lv:T+ξ-ξ%2-ψ≤v):
  0≤4*k-2*l+a+13*i+zd+2*v:=by
 by_contra KG
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤y∧y≤1:=by have:=p.source;omega
 have hi:0≤ i∧i≤e∧e≤1:=by have:=p.site;omega
 have ho:o=2*d+y:=by have:=p.Zd;omega
 have hf:=p.factor
 have hθ:=p.tX
 have hz:=p.Px
 have kk:m-2*i≤k:=by clear * - kd; omega
 have x0:2*θ-m≥0:=by omega
 have I7q:0<2*m-θ∨k+2*i=0:=by
  clear * - hl even ha hm kk lc tp KG hi hz
  omega
 rcases I7q with AVB|Ccq
 ·rw[max_eq_right AVB.le] at hl
  have sim:5*(k+2*i-m)+3*(2*m-θ+2*i-l)+(2*θ-m)+2*a+2*zd+4*H+4*(T+k+3*i)<4+2*i:=
   by clear * - lv KG xe ye tp; omega
  have AD1:0≤k+2*i-m∧0≤2*m-θ+2*i-l:=OC kk hl
  have hp:=p.polar
  have Sf:H=0:=by clear * - AD1 sim x0 ha hz hn tp hc hi; omega
  have lim:k+2*i=m:=by
   clear * - sim x0 ha hz hn tp AD1 AVB kd even hi
   omega
  have K2:0<Z→Z≤max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.AFy z).1;rwa [gg] at h
  have hq:=p.ADu
  have MO:a≤2*o+y+i:=OC hh hf
  have pr:θ-m<(m+1)/2:=by
   clear * - lim sim x0 ha hz hn tp AD1 AVB kd even hi node go hθ ho hy g0 MO
   grind -ring
  have pr:=hp pr
  have ll:l=2*m-θ+2*i:=by clear * - lim sim x0 ha hz hn tp AD1 hi par hθ ho; omega
  have eq:2*θ=m∧ψ=0∧ξ%2=1:=by
   clear * - lim ll sim x0 ha hz Sf tp pr xe ye lv KG hi even
   by_cases it:i=0<;>by_cases aa:a=0<;>omega
  have y1:y=1:=by clear * - eq ho hθ lim xe pr Sf hy; omega
  have Qw:4*g≥y+m+i-a:=by
   have z:max 0 (θ-(m+1)/2-a-e+i)=0:=OD eq ha hi
   rw[z] at WW
   clear * - WW gg hq ho pr hθ
   omega
  have A0z:i=1∧a=0∧o= -1:=by
   clear * - eq hi Qw hθ ha y1 ho MO lim even sim hz Sf tp AD1; omega
  have BCL:zd=0∨zd=1∨zd=2:=by clear * - lim sim x0 ha hz hn tp AD1 hi; omega
  clear * - A0z go flat tp eq sim lim x0 hz Sf pr hθ ll ha BCL
  rcases BCL with z|z|z<;>omega
 ·have m0:m=0:=OD kk hm Ccq
  have shape:l≤2*i∧a+zd≤2:=by
   clear * - hl m0 hu Ccq lc tp KG hi hz ha even; omega
  have tl: -i≤T:=OC Ccq tp
  have ro:=p.AEc
  have MO:a≤2*o+y+i:=OC hh hf
  have FKp:i=1→y=(if 0<g then 1 else 0):=by
   intro ii;exact node (OC ii hi)
  have pz:0<Z→Z≤max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.AFy z).1;rwa [gg] at h
  clear * - rel pz par hc tl KG Ccq lc even hz xe ye shape hθ ho hy m0 ro hu flat go FKp MO ha hi lv g0
  by_cases I:i=0<;>by_cases G0:g=0<;>grind -ring
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem SfZ (p:Rows) (yy:y=j) (bs:0≤b∧b≤ i)
  (even:k%2=0) (tp:0≤T+k+3*i)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (node:e=1→y=(if 0<g then 1 else 0))
  (ro: -KZ-1+e≤4*R)
  (charge:R+T-(R+T)%2≤v):
  0≤6*k+3*a-a%2+20*i-2*b+4*v:=by
 by_contra KG
 have ha:=p.leading
 have hh:=p.middle
 have hm:=p.Sk
 have mt:=p.AD6
 have hk:=p.oA
 have hs:=p.site
 have hi:0≤ i∧i≤1:=by clear * - hs; omega
 have rl:=p.AEc
 have q:=p.Uu
 have OJ: -m-2*i-2*a≤4*R:=OD mt rl hm
 have small:k+(a-a%2)+4*i-2*b<4:=by
  clear * - hk OJ charge tp KG; omega
 have simple:0≤k+2*i∧0≤a-a%2:=OD ha hk hm
 have bound:m=0→ -a-3*i-1+e≤4*R:=by
  intro z; clear * - ro q z hs hh ha; omega
 have flat:i=0∧k=2∧m=2∧a=1∧R= -1:=by
  clear * - small ha hk hi hm even bs charge tp KG Ov bound hs OJ simple
  by_cases zero:m=0
  ·have h:=bound zero
   clear * - h zero hs small ha hk even bs charge tp KG Ov simple
   rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>by_cases K:k= -2<;>by_cases A:a=0<;>by_cases B:a=1<;>by_cases KK:k=0<;>omega
  ·clear * - zero small ha hk hi hm even bs charge tp KG Ov OJ simple
   by_cases I:i=0<;>by_cases A:a=0<;>by_cases B:a=1<;>by_cases K:k=0<;>omega
 have th:θ=1:=OD mt rl flat
 have ep:=p.ALS
 have f:=p.factor
 have wk:=p.tX
 have hd:=p.Zd
 have hj:=p.ABq
 clear * - flat th hs ep f wk hd hj yy node hh
 omega
