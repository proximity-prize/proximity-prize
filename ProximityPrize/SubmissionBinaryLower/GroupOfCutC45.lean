import ProximityPrize.SubmissionBinaryLower.AlphaCut680
import ProximityPrize.SubmissionBinaryLower.AlphaCut681
import ProximityPrize.SubmissionBinaryLower.AlphaCut682
import ProximityPrize.SubmissionBinaryLower.AlphaCut683
import ProximityPrize.SubmissionBinaryLower.AlphaCut684
import Mathlib.Tactic.IntervalCases
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem S2J (p:Rows) (yy:y=j) (gg:G=g) (g0:0≤g)
  (rel:l≤2*Z-o) (par:l%2=y) (even:(k+2*a)%4=0) (tp:0≤T+k+3*i)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (node:e=1→y=(if 0<g then 1 else 0))
  (flat:(R-T)%4=0) (go:(g-zd)%4=0) (H ξ ψ:ℤ) (hn:0≤H) (hc:H+i≤1)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=θ-l-2*a-4*R)
  (lc:T-ψ%2≤v) (lv:T+ξ-ξ%2-ψ≤v):
  0≤17*k-6*l+4*a-4*(a%2)+58*i+4*zd+8*v+4*T:=by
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
 have kk:m-2*i≤k:=OB kd
 have x0:2*θ-m≥0:=by omega
 have base:a%2≤a:=OB ha
 have two:(k+2*i)%2=0:=OB even
 have AD1:0≤k+2*i∧m≤k+2*i:=OC kk hm
 have I7q:0<2*m-θ∨k+2*i=0:=by
  clear * - hl even base hm kk lc tp KG hi hz
  omega
 have MO:a≤2*o+y+i:=OC hh hf
 have FKp:i=1→y=(if 0<g then 1 else 0):=by
  intro ii;exact node (OC ii hi)
 have pz:0<Z→Z≤max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.AFy z).1;rwa [gg] at h
 rcases I7q with AVB|Ccq
 ·rw[max_eq_right AVB.le] at hl
  have sim:7*(k+2*i-m)+4*(2*m-θ+2*i-l)+(2*θ-m)+4*(a-a%2)+4*zd+8*H+12*(T+k+3*i)<8:=
   by clear * - lv KG xe ye; lia
  have Sf:H=0∧T= -k-3*i∧a≤1∧zd≤1:=by
   clear * - sim x0 ha base hl AD1 hz hn tp; omega
  have lim:k+2*i=m∧l=2*m-θ+2*i:=by
   clear * - sim x0 ha base hl AD1 hz hn tp AVB kd even hi par hθ ho;omega
  have pr:=p.polar
  have hq:=p.ADu
  have OJ:=p.AEc
  have du:0≤2*θ-m∧2*θ-m+4*zd<8:=by
   clear * - sim lim x0 hz Sf ha; lia
  by_cases heavyM:θ-m<(m+1)/2
  ·have C1P:=pr heavyM
   have c:2*o-(2*θ-m)≤a-i-y∨3*(2*o-(2*θ-m))≤2*o-2*y+2-2*i:=by
    clear * - WW hq gg hθ ho C1P hi
    by_cases pos:0<θ-(m+1)/2-a-e+i
    ·right
     have b:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
      exact OB pos
     omega
    ·left
     have b:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=OB pos
     rw[b] at WW
     omega
   have ff:(3*o+6*zd-(2*θ-m)+i-a)%8=0:=by
    clear * - flat C1P Sf lim hθ go; lia
   have ek:(2*o-(2*θ-m)-2*i+2*a)%4=0:=by
    exact OD even lim hθ
   have f4:(4*o-3*(2*θ-m))%8=4:=by
    have xi:ξ%2=1:=by clear * - lv KG xe ye sim x0 lim hz Sf ha; lia
    clear * - xi lim hθ xe C1P Sf; lia
   have a1:=Sf.2.2.1
   clear * - hy hi ho MO ha hz du c ff ek f4 a1
   generalize 2*θ-m=d0 at du c ff ek f4
   have oo : -1≤ o∧o≤6:=by clear * - du c hy hi ha hz MO a1;lia
   obtain ⟨ol,ou⟩:=oo
   rcases (show i=0∨i=1 by clear * - hi; omega) with rfl|rfl <;>
    rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
    rcases (show a=0∨a=1 by clear * - ha a1; omega) with rfl|rfl <;>
    (interval_cases o<;>omega)
  ·have mb:m≤3:=OD heavyM hz du
   have fixed:m=2∧θ=3∧zd=0:=by
    clear * - heavyM mb hm even AVB lim du hz; lia
   have K2:g=0∧o=3∧y=1:=by
    clear * - fixed go hθ hy ho MO hi ha g0; lia
   have ix:i=0∧k=2∧l=1∧a=1:=by
    clear * - fixed K2 FKp hi even lim Sf ha
    obtain ⟨eq,_,_⟩:=K2
    rw[eq] at FKp
    simp at FKp
    omega
   have P:=pz (OD ix rel K2)
   have pr:=p.AEc
   clear * - fixed K2 ix P Sf WW gg hq ho hi flat KG xe ye lc lv pr rel
   lia
 ·have m0:m=0:=OD kk hm Ccq
  have shape:l≤2*i∧a-a%2+zd≤2:=by
   clear * - hl m0 hu Ccq lc tp KG hi hz ha even; omega
  have tl: -i≤T:=OC Ccq tp
  have ro:=p.AEc
  have MO:a≤2*o+y+i:=OC hh hf
  have FKp:i=1→y=(if 0<g then 1 else 0):=by
   intro ii;exact node (OC ii hi)
  have pz:0<Z→Z≤max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.AFy z).1;rwa [gg] at h
  clear * - rel pz par hc tl KG Ccq lc even hz xe ye shape hθ ho hy m0 ro hu flat go FKp MO ha hi lv g0
  by_cases I:i=0<;>by_cases G0:g=0<;>grind -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem Sfa (p:Rows) (yy:y=j) (bs:0≤b∧b≤ i) (even:k%2=0)
  (AAo:0≤6*k+3*a-a%2+20*i-2*b+4*v):
  0≤6*k+4*a+2*d-4*(a%2)+22*i-2*b+4*v:=by
 have hh:=p.middle
 have hf:=p.factor
 have ha:=p.leading
 have hy:=p.source
 have hi:=p.site
 have ho:=p.Zd
 have MO : -i≤ d:=by clear * - hh hf ha hy hi ho yy; omega
 by_cases odd:a%2=1<;>by_cases it:i=0<;>lia
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {a d b i e y r s:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
private theorem K3 {N:ℤ}
  (hi:0≤ i∧i≤e∧e≤1) (hy:0≤y∧y≤1) (ha:0≤a) (MO:a≤4*d+3*y+i)
  (bs:0≤b∧b≤ i) (bt:a=0→b≤0)
  (H:ℤ) (hn:0≤H) (hc:H+i≤1)
  (m4:(3*N+4*H-4*d-2*y)%8=0) (m2:(N-2*i+2*a)%4=0)
  (MG:N+i+y≤a∨3*N≤4*d+2-2*e)
  (KX:5*a+10*d-4*(a%2)-8*b+y-i+2*H<7*N)
  (par:a+e-i<N→(a+e-i-N)%2=0)
  (AJO:i=1→y=0→(N+2*d+y+i-a)%8=0)
  (K5:¬ (i=1∧N=0∧a=1∧b=1∧y=0)):False:=by
 have AQr: -i≤d:=OE ha MO hy hi
 have de:d+1≥0:=by lia
 have K6:a%2≤a:=by omega
 have it:i=0∨i=1:=by lia
 have yt:y=0∨y=1:=by lia
 have b1:b=0∨b=1:=by lia
 have hx:H=0∨H=1:=by lia
 have ZJ:e=0→a=1→N=2→False:=by
  intro ee aa nn
  have:=par (by omega)
  omega
 clear par
 rcases MG with j|j
 ·have dc:d≤5:=by
   clear * - j KX ha MO hy bs hi hn
   by_cases it:i=0<;>by_cases yt:y=0<;>lia
  have dl: -1≤d:=by omega
  rcases it with rfl|rfl<;>rcases yt with rfl|rfl<;>rcases b1 with rfl|rfl<;>rcases hx with rfl|rfl<;>
   (interval_cases d<;>omega)
 ·have ac:a≤4:=by
   clear * - j KX ha MO hy bs hi hn AQr
   by_cases it:i=0<;>by_cases yt:y=0<;>lia
  interval_cases a<;>rcases it with rfl|rfl<;>rcases yt with rfl|rfl<;>
   first | omega | grind (liaSteps:=3000) -ring
theorem Oyz (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (even:(k+2*a)%4=0) (node:e=1→y=(if 0<g then 1 else 0))
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (bs:0≤b∧b≤ i)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (one:b=1→a=1→k= -2→0≤R) (flat:(R-T)%4=0)
  (tp:0≤T+k+3*i) (ro: -KZ-1+e≤4*R)
  (H:ℤ) (hn:0≤H) (hc:H+i≤1) (AKY:(k+4*H-2*a-4*R)%8=0):
  0≤10*k-13*Z+3*a+4*d-2*(a%2)+33*i-4*b+R+H:=by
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
 have base:a%2≤a:=OB ha
 have two:(k+2*i)%2=0:=OB even
 have rem:k+2*i=m→(m+2*a-2*i)%4=0:=OB even
 have FJx (aa:a=0):b≤k+2*i-m:=by clear * - aa Ov bs hi low; omega
 by_contra! KG
 have pos:0<Z:=by
  clear * - KG low hm hi ha hy MO dd even bs FJx rl hn
  by_cases aa:a=0<;>lia
 have hp:=p.Uu
 have ft:=p.mX
 obtain ⟨h1,h2⟩:=p.AFy pos
 have h4:4*Z≤KZ+1-y:=OE h2 ft hz hy
 have cc:KZ=a+3*i∨KZ=4*m+4*i-e∨KZ=2*m+a+2*i-h:=OB hp
 have AE6:=p.ALS
 have A0z:¬ (i=1∧k= -2∧a=1∧b=1):=by
  rintro ⟨iv,kv,av,bo⟩
  have rn:=one bo av kv
  have tz:T= -1∧Z=1:=by clear * - rn h1 hz tp g0 iv kv pos; omega
  have dn:0≤d:=OE av MO hy hi
  clear * - iv kv av bo rn flat tz dn KG hn
  omega
 have pe (small:a+e-i<m):(a+e-i-m)%2=0:=AE6 (by lia) small
 have ee:e=0∨e=1:=by omega
 have ha0:0≤a-a%2:=by omega
 have pz:0≤k+2*i:=by omega
 have kv:k+2*i≤m∨m+1≤k+2*i:=by omega
 have Dtg (pp:KZ≤2*m+a+3*i):False:=by
  have bd:40*(k+2*i-m)+12*m+2*a+6*i-8*(a%2)-16*b+4*H+y+e<14:=by
   clear * - pp ro h4 KG MO
   omega
  have km:k+2*i=m∧m=0:=by
   clear * - bd low even hm hi ha hy bs hn
   by_cases it:i=0<;>by_cases ao:a%2=0<;>lia
  have za:a%2=i:=OD km even hi
  have extra: -i≤T:=OC tp km
  have bnd:Z≤ -R∨Z≤ i:=OE extra h1 hz g0
  clear * - pp ro h4 KG pos hi ha MO hy bs A0z even hn hc km za bnd AKY
  by_cases it:i=0
  ·clear AKY;lia
  have ar:a≤17:=by clear * - pp ro h4 KG km hi ha MO hy bs hn; lia
  have eq:k= -2∧H=0:=by clear * - it hi hn hc km; omega
  obtain ⟨eqk,eqH⟩:=eq
  rw[eqk,eqH] at AKY
  rcases (show i=1 by clear * - it hi; omega) with rfl
  rcases (show b=0∨b=1 by clear * - bs; omega) with rfl|rfl <;>
   rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
   (have K7:0≤a∧a≤17:=⟨ha,ar⟩;interval_cases a<;>omega)
 rcases cc with aa|mm|bb
 ·exact Dtg (OC aa hm)
 ·have tl: -m-i≤T:=OD mm ft hi
  have zm:Z≤m+i:=OE mm h4 hi hy
  rcases le_max_iff.mp h1 with left|right
  ·have Cfp:Z≤ -R:=OC left hz
   have dd0:10*(k+2*i-m)+2*m+2*i-2*(a%2)-4*b+H<3*y:=by
    clear * - Cfp rl zm KG MO; omega
   have lim:k+2*i=m∧m≤2:=by
    clear * - dd0 low hm hi even bs hn hy; omega
   have ac:a≤7:=by clear * - KG lim hi ha MO hy bs hn Cfp zm ro mm; lia
   clear * - mm Cfp ro pos zm h4 hm hi ha hy MO even A0z bs rl AKY hc hn KG FJx pe dd lim ac
   rcases (show (i=0∧b=0)∨(i=1∧b=0)∨(i=1∧b=1) by clear * - hi bs; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
    rcases (show H=0∨H=1 by clear * - hn hc; omega) with rfl|rfl <;>
    (interval_cases a<;>omega)
  have upper:Z+g≤m+i:=OC right tl
  have AAO:10*(k+2*i-m)+3*a+4*d-2*(a%2)-4*b+R+H+13*(m+i-Z-g)<3*m-13*g:=by
   exact OB KG
  have rt:T≤ -(Z+g):=OB right
  by_cases AVB:θ-m<(m+1)/2
  ·obtain ⟨OJ,aux⟩:=AJO AVB
   have O1:20*(k+2*i-m)+5*a+10*d-4*(a%2)-8*b+y-i+2*H+26*(m+i-Z-g)<7*(m-4*g):=by
    clear * - AAO OJ ho hθ; lia
   have cd:m-4*g+i+y≤a∨3*(m-4*g)≤4*d+2-2*e:=OB aux
   have Kw:k+2*i=m∧Z+g=m+i:=by
    clear * - O1 cd hm low ha MO hy FJx bs hi dd upper hn
    by_cases it:i=0<;>by_cases ab:a=0<;>omega
   obtain ⟨ku,zz⟩:=Kw
   rw[zz] at rt
   have tx:T= -m-i:=OC tl rt
   rw[tx] at flat
   have m4:(3*(m-4*g)+4*H-4*d-2*y)%8=0:=by
    clear * - AKY OJ ho hθ ku; lia
   have m2:(m-4*g-2*i+2*a)%4=0:=OC ku even
   have ih:i=1→y=0→g=0:=by
    intro ii yy
    have nd:=node (OC ii hi)
    clear * - yy nd g0
    split_ifs at nd<;>omega
   apply K3 hi hy ha MO bs (fun a0 => by have hi:=FJx a0; clear * - hi ku;omega) H hn hc m4 m2 cd
   ·clear * - O1 ku zz; omega
   ·intro lt
    have hh:=pe (OC lt g0)
    exact OB hh
   ·intro ii yy
    have gg:=ih ii yy
    clear * - flat OJ hθ ho gg; omega
   ·rintro ⟨ii,zi,aa,bo,yy⟩
    have gg:=ih ii yy
    clear * - A0z gg zi ii aa bo ku; omega
  ·have lr:(m+1)/2-i≤a+2*R:=OC AVB pl
   have ABI:40*(k+2*i-m)+10*a-8*(a%2)-16*b+m-2*i+4*H+52*(m+i-Z-g)+36*g<8*y:=by
    clear * - AAO AVB lr ho hθ; omega
   have bound:k+2*i=m∧Z=m+i∧g=0∧a≤3:=by
    clear * - ABI hi hy bs hm low upper ha hn g0; omega
   obtain ⟨ku,zz,gz,ac⟩:=bound
   have tx:T= -m-i:=OE tl rt gz zz
   have K4:y+i≤1:=OE h4 mm zz hi
   rw[tx] at flat
   have KX:3*a-2*(a%2)-4*b+R+H<2*y:=by
    clear * - AVB hθ ho gz AAO ku zz; omega
   have bt:a=0→b≤0:=OC FJx ku
   clear * - hi hy bs hm ha hn hc KX ku zz pos flat K4 AKY even lr A0z bt ac
   rcases (show (i=0∧b=0)∨(i=1∧b=0)∨(i=1∧b=1) by clear * - hi bs; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
    rcases (show H=0∨H=1 by clear * - hn hc; omega) with rfl|rfl <;>
    (interval_cases a<;>lia)
 ·exact Dtg (OC bb hh)
