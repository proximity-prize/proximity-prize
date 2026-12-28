import ProximityPrize.SubmissionBinaryLower.AlphaCut680
import ProximityPrize.SubmissionBinaryLower.AlphaCut681
import ProximityPrize.SubmissionBinaryLower.AlphaCut682
import ProximityPrize.SubmissionBinaryLower.AlphaCut683
import ProximityPrize.SubmissionBinaryLower.AlphaCut684
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem uDi8 (p:Rows) (yy:y=j) (gg:G=g) (g0:0≤ g)
  (rel:l≤2*Z-o) (par:l%2=y) (even:(k+2*a)%4=0) (tp:0≤ T+k+3*i)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (node:e=1 → y=(if 0< g then 1 else 0))
  (flat:(R-T)%4=0) (go:(g-zd)%4=0) (H ξ ψ:ℤ) (hn:0≤ H) (hc:H+i≤1)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=θ-l-2*a-4*R)
  (lc:T-ψ%2≤ v) (lv:T+ξ-ξ%2-ψ≤ v) :
  0≤17*k-6*l+4*a-4*(a%2)+58*i+4*zd+8*v+4*T:=by
 by_contra bad
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have ho:o=2*d+y:=by have:=p.second_factor; omega
 have hf:=p.factor
 have hθ:=p.wronskian
 have hz:=p.denominator
 have kk:m-2*i≤k:=by clear * - kd; omega
 have x0:2*θ-m≥0:=by omega
 have base:a%2≤ a:=by clear * - ha; omega
 have two:(k+2*i)%2=0:=by clear * - even;omega
 have tight:0≤ k+2*i∧m≤k+2*i:=by clear * - kk hm;omega
 have fake:0<2*m-θ∨k+2*i=0:=by
  clear * - hl even base hm kk lc tp bad hi hz
  omega
 have fee:a≤2*o+y+i:=by clear * - hh hf; omega
 have node':i=1 → y=(if 0< g then 1 else 0):=by
  intro ii; exact node (by clear * - ii hi; omega)
 have pz:0< Z → Z ≤ max (-(zd+R)) (-(g+T)):=by intro z; have h:=(p.second_companion z).1; rwa [gg] at h
 rcases fake with heavy|shallow
 ·rw[max_eq_right heavy.le] at hl
  have sim:7*(k+2*i-m)+4*(2*m-θ+2*i-l)+(2*θ-m)+4*(a-a%2)+4*zd+8*H+12*(T+k+3*i)<8 :=
   by clear * - lv bad xe ye; omega
  have hn0:H=0∧T= -k-3*i∧a≤1∧zd≤1:=by
   clear * - sim x0 ha base hl tight hz hn tp; omega
  have lim:k+2*i=m∧l=2*m-θ+2*i:=by
   clear * - sim x0 ha base hl tight hz hn tp heavy kd even hi par hθ ho;omega
  have pr:=p.polar
  have hq:=p.second_wronskian
  have pol:=p.polar_lower
  have du:0≤2*θ-m∧2*θ-m+4*zd<8:=by
   clear * - sim lim x0 hz hn0 ha; omega
  by_cases heavyM:θ-m<(m+1)/2
  ·have hpol:=pr heavyM
   have c:2*o-(2*θ-m)≤a-i-y∨3*(2*o-(2*θ-m))≤2*o-2*y+2-2*i:=by
    clear * - sharp hq gg hθ ho hpol hi
    by_cases pos:0<θ-(m+1)/2-a-e+i
    ·right
     have b:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
      clear * - pos; omega
     omega
    ·left
     have b:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
     rw[b] at sharp
     omega
   have ff:(3*o+6*zd-(2*θ-m)+i-a)%8=0:=by
    clear * - flat hpol hn0 lim hθ go; omega
   have ek:(2*o-(2*θ-m)-2*i+2*a)%4=0:=by
    clear * - even lim hθ; omega
   have f4:(4*o-3*(2*θ-m))%8=4:=by
    have xi:ξ%2=1:=by clear * - lv bad xe ye sim x0 lim hz hn0 ha; omega
    clear * - xi lim hθ xe hpol hn0; omega
   have a1:=hn0.2.2.1
   clear * - hy hi ho fee ha hz du c ff ek f4 a1
   generalize 2*θ-m=d0 at du c ff ek f4
   have oo : -1≤ o∧o≤6:=by clear * - du c hy hi ha hz fee a1;omega
   obtain ⟨ol,ou⟩:=oo
   rcases (show i=0∨i=1 by clear * - hi; omega) with rfl|rfl <;>
    rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
    rcases (show a=0∨a=1 by clear * - ha a1; omega) with rfl|rfl <;>
    (interval_cases o <;> omega)
  ·have mb:m≤3:=by clear * - heavyM hz du;omega
   have fixed:m=2∧θ=3∧zd=0:=by
    clear * - heavyM mb hm even heavy lim du hz; omega
   have fixg:g=0∧o=3∧y=1:=by
    clear * - fixed go hθ hy ho fee hi ha g0; omega
   have ix:i=0∧k=2∧l=1∧a=1:=by
    clear * - fixed fixg node' hi even lim hn0 ha
    obtain ⟨eq,_,_⟩:=fixg
    rw[eq] at node'
    simp at node'
    omega
   have P:=pz (by clear * - ix rel fixg; omega)
   have pr:=p.polar_lower
   clear * - fixed fixg ix P hn0 sharp gg hq ho hi flat bad xe ye lc lv pr rel
   omega
 ·have m0:m=0:=by clear * - kk hm shallow; omega
  have shape:l≤2*i∧a-a%2+zd≤2:=by
   clear * - hl m0 hu shallow lc tp bad hi hz ha even; omega
  have tl : -i≤ T:=by clear * - shallow tp; omega
  have ro:=p.polar_lower
  have fee:a≤2*o+y+i:=by clear * - hh hf; omega
  have node':i=1 → y=(if 0< g then 1 else 0):=by
   intro ii; exact node (by clear * - ii hi; omega)
  have pz:0< Z → Z ≤ max (-(zd+R)) (-(g+T)):=by intro z; have h:=(p.second_companion z).1; rwa [gg] at h
  clear * - rel pz par hc tl bad shallow lc even hz xe ye shape hθ ho hy m0 ro hu flat go node' fee ha hi lv g0
  by_cases I:i=0<;>by_cases G0:g=0<;>grind -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem uDAF (p:Rows) (yy:y=j) (bs:0≤ b∧b≤ i) (even:k%2=0)
  (prior:0≤6*k+3*a-a%2+20*i-2*b+4*v) :
  0≤6*k+4*a+2*d-4*(a%2)+22*i-2*b+4*v:=by
 have hh:=p.middle
 have hf:=p.factor
 have ha:=p.leading
 have hy:=p.source
 have hi:=p.site
 have ho:=p.second_factor
 have fee : -i≤ d:=by clear * - hh hf ha hy hi ho yy; omega
 by_cases odd:a%2=1<;>by_cases it:i=0<;>omega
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
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
private theorem uCNd {N:ℤ}
  (hi:0≤ i∧i≤ e∧e≤1) (hy:0≤ y∧y≤1) (ha:0≤ a) (fee:a≤4*d+3*y+i)
  (bs:0≤ b∧b≤ i) (bt:a=0→ b≤0)
  (H:ℤ) (hn:0≤ H) (hc:H+i≤1)
  (m4:(3*N+4*H-4*d-2*y)%8=0) (m2:(N-2*i+2*a)%4=0)
  (cut:N+i+y≤ a∨3*N≤4*d+2-2*e)
  (pay:5*a+10*d-4*(a%2)-8*b+y-i+2*H<7*N)
  (par:a+e-i< N→(a+e-i-N)%2=0)
  (hard:i=1 → y=0 → (N+2*d+y+i-a)%8=0)
  (exclude:¬ (i=1∧N=0∧a=1∧b=1∧y=0)):False:=by
 have cheap : -i≤ d:=by clear * - ha fee hy hi;omega
 have de:d+1≥0:=by omega
 have asmall:a%2≤a:=by omega
 have it:i=0∨i=1:=by omega
 have yt:y=0∨y=1:=by omega
 have b1:b=0∨b=1:=by omega
 have hx:H=0∨H=1:=by omega
 have exc:e=0 → a=1 → N=2 → False:=by
  intro ee aa nn
  have:=par (by omega)
  omega
 clear par
 rcases cut with j|j
 ·have dc:d≤5:=by
   clear * - j pay ha fee hy bs hi hn
   by_cases it:i=0<;>by_cases yt:y=0<;>omega
  have dl : -1≤ d:=by omega
  rcases it with rfl|rfl <;> rcases yt with rfl|rfl <;> rcases b1 with rfl|rfl <;> rcases hx with rfl|rfl <;>
   (interval_cases d <;> omega)
 ·have ac:a≤4:=by
   clear * - j pay ha fee hy bs hi hn cheap
   by_cases it:i=0<;>by_cases yt:y=0<;>omega
  interval_cases a<;>rcases it with rfl|rfl<;>rcases yt with rfl|rfl <;>
   first | omega | grind (liaSteps:=3000) -ring
theorem cutC45 (p:Rows) (g0:0≤g) (gg:g=G) (yy:y=j)
  (even:(k+2*a)%4=0) (node:e=1 → y=(if 0< g then 1 else 0))
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (bs:0≤b∧b ≤ i)
  (boost:b=1 → a=0 → m+1≤k+2*i)
  (one:b=1 → a=1 → k= -2 → 0≤ R) (flat:(R-T)%4=0)
  (tp:0≤T+k+3*i) (ro : -π₀-1+e≤4*R)
  (H:ℤ) (hn:0≤ H) (hc:H+i≤1) (angle:(k+4*H-2*a-4*R)%8=0) :
  0≤10*k-13*Z+3*a+4*d-2*(a%2)+33*i-4*b+R+H:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤ y∧y≤1:=by have:=p.source; omega
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R∧(y+m+i-a≤4*g∨m+e+(m+1)/2-2*d-1≤6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  clear * - hq sharp pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a≤4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i≤2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i≤k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a≤4*R:=by clear * - pl hu hm; omega
 have low:0≤k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have base:a%2≤a:=by clear * - ha; omega
 have two:(k+2*i)%2=0:=by clear * - even; omega
 have rem:k+2*i=m → (m+2*a-2*i)%4=0:=by clear * - even; omega
 have base0 (aa:a=0):b≤k+2*i-m:=by clear * - aa boost bs hi low; omega
 by_contra! bad
 have pos:0<Z:=by
  clear * - bad low hm hi ha hy fee dd even bs base0 rl hn
  by_cases aa:a=0<;>omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z≤π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀=a+3*i∨π₀=4*m+4*i-e∨π₀=2*m+a+2*i-h:=by clear * - hp; omega
 have parity:=p.parity37
 have corner:¬ (i=1∧k= -2∧a=1∧b=1):=by
  rintro ⟨iv,kv,av,bo⟩
  have rn:=one bo av kv
  have tz:T= -1∧Z=1:=by clear * - rn h1 hz tp g0 iv kv pos; omega
  have dn:0≤ d:=by clear * - av fee hy hi; omega
  clear * - iv kv av bo rn flat tz dn bad hn
  omega
 have pe (small:a+e-i< m):(a+e-i-m)%2=0:=parity (by omega) small
 have ee:e=0∨e=1:=by omega
 have ha0:0≤ a-a%2:=by omega
 have pz:0≤ k+2*i:=by omega
 have kv:k+2*i≤ m∨m+1≤ k+2*i:=by omega
 have slim (pp:π₀≤2*m+a+3*i):False:=by
  have bd:40*(k+2*i-m)+12*m+2*a+6*i-8*(a%2)-16*b+4*H+y+e<14:=by
   clear * - pp ro h4 bad fee
   omega
  have km:k+2*i=m∧m=0:=by
   clear * - bd low even hm hi ha hy bs hn
   by_cases it:i=0<;>by_cases ao:a%2=0<;>omega
  have za:a%2=i:=by clear * - km even hi; omega
  have extra : -i≤ T:=by clear * - tp km;omega
  have bnd:Z≤ -R∨Z≤ i:=by clear * - extra h1 hz g0;omega
  clear * - pp ro h4 bad pos hi ha fee hy bs corner even hn hc km za bnd angle
  by_cases it:i=0
  ·clear angle; omega
  have ar:a≤17:=by clear * - pp ro h4 bad km hi ha fee hy bs hn; omega
  have eq:k= -2∧H=0:=by clear * - it hi hn hc km; omega
  obtain ⟨eqk,eqH⟩:=eq
  rw[eqk,eqH] at angle
  rcases (show i=1 by clear * - it hi; omega) with rfl
  rcases (show b=0∨b=1 by clear * - bs; omega) with rfl|rfl <;>
   rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
   (have har : 0 ≤ a ∧ a ≤ 17 := ⟨ha, ar⟩; interval_cases a <;> omega)
 rcases cc with aa|mm|bb
 ·exact slim (by clear * - aa hm;omega)
 ·have tl : -m-i≤T:=by clear * - mm ft hi; omega
  have zm:Z ≤ m+i:=by clear * - mm h4 hi hy; omega
  rcases le_max_iff.mp h1 with left|right
  ·have less:Z≤ -R:=by clear * - left hz; omega
   have dd0:10*(k+2*i-m)+2*m+2*i-2*(a%2)-4*b+H<3*y:=by
    clear * - less rl zm bad fee; omega
   have lim:k+2*i=m∧m≤2:=by
    clear * - dd0 low hm hi even bs hn hy; omega
   have ac:a≤7:=by clear * - bad lim hi ha fee hy bs hn less zm ro mm; omega
   clear * - mm less ro pos zm h4 hm hi ha hy fee even corner bs rl angle hc hn bad base0 pe dd lim ac
   rcases (show (i=0∧b=0)∨(i=1∧b=0)∨(i=1∧b=1) by clear * - hi bs; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
    rcases (show H=0∨H=1 by clear * - hn hc; omega) with rfl|rfl <;>
    (interval_cases a <;> omega)
  have upper:Z+g ≤ m+i:=by clear * - right tl; omega
  have bill:10*(k+2*i-m)+3*a+4*d-2*(a%2)-4*b+R+H+13*(m+i-Z-g)<3*m-13*g:=by
   clear * - bad; omega
  have rt:T≤ -(Z+g):=by clear * - right; omega
  by_cases heavy:θ-m<(m+1)/2
  ·obtain ⟨pol,aux⟩:=hard heavy
   have gap:20*(k+2*i-m)+5*a+10*d-4*(a%2)-8*b+y-i+2*H+26*(m+i-Z-g)<7*(m-4*g):=by
    clear * - bill pol ho hθ; omega
   have cd:m-4*g+i+y≤ a∨3*(m-4*g)≤4*d+2-2*e:=by clear * - aux;omega
   have cap:k+2*i=m∧Z+g=m+i:=by
    clear * - gap cd hm low ha fee hy base0 bs hi dd upper hn
    by_cases it:i=0<;>by_cases ab:a=0<;>omega
   obtain ⟨ku,zz⟩:=cap
   rw[zz] at rt
   have tx:T= -m-i:=by clear * - tl rt;omega
   rw[tx] at flat
   have m4:(3*(m-4*g)+4*H-4*d-2*y)%8=0:=by
    clear * - angle pol ho hθ ku; omega
   have m2:(m-4*g-2*i+2*a)%4=0:=by clear * - ku even; omega
   have ih:i=1 → y=0 → g=0:=by
    intro ii yy
    have nd:=node (by clear * - ii hi; omega)
    clear * - yy nd g0
    split_ifs at nd<;>omega
   apply uCNd hi hy ha fee bs (fun a0 => by have hi:=base0 a0; clear * - hi ku;omega) H hn hc m4 m2 cd
   ·clear * - gap ku zz; omega
   ·intro lt
    have hh:=pe (by clear * - lt g0;omega)
    clear * - hh; omega
   ·intro ii yy
    have gg:=ih ii yy
    clear * - flat pol hθ ho gg; omega
   ·rintro ⟨ii,zi,aa,bo,yy⟩
    have gg:=ih ii yy
    clear * - corner gg zi ii aa bo ku; omega
  ·have lr:(m+1)/2-i≤a+2*R:=by clear * - heavy pl; omega
   have lite:40*(k+2*i-m)+10*a-8*(a%2)-16*b+m-2*i+4*H+52*(m+i-Z-g)+36*g<8*y:=by
    clear * - bill heavy lr ho hθ; omega
   have bound:k+2*i=m∧Z=m+i∧g=0∧a≤3:=by
    clear * - lite hi hy bs hm low upper ha hn g0; omega
   obtain ⟨ku,zz,gz,ac⟩:=bound
   have tx:T= -m-i:=by clear * - tl rt gz zz; omega
   have hyi:y+i≤1:=by clear * - h4 mm zz hi;omega
   rw[tx] at flat
   have pay:3*a-2*(a%2)-4*b+R+H<2*y:=by
    clear * - heavy hθ ho gz bill ku zz; omega
   have bt:a=0 → b≤0:=by clear * - base0 ku; omega
   clear * - hi hy bs hm ha hn hc pay ku zz pos flat hyi angle even lr corner bt ac
   rcases (show (i=0∧b=0)∨(i=1∧b=0)∨(i=1∧b=1) by clear * - hi bs; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (show y=0∨y=1 by clear * - hy; omega) with rfl|rfl <;>
    rcases (show H=0∨H=1 by clear * - hn hc; omega) with rfl|rfl <;>
    (interval_cases a <;> omega)
 ·exact slim (by clear * - bb hh;omega)
