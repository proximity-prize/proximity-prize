import ProximityPrize.SubmissionBinaryLower.CompanionOrders51
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.Local48N
import ProximityPrize.SubmissionBinaryLower.CrossLog41
import ProximityPrize.SubmissionBinaryLower.CrossLog47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionQuotient6435
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionLog6435
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

section
set_option maxHeartbeats 16000000
variable {o g a h y m k Q l R T θ G j d pole₀ π₀ zd i e b V P yd:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d pole₀ π₀ zd i e
private theorem flat51 (p:Rows) (bs:0≤b∧b≤ i) (g0:0≤g) (gp:0≤G)
    (par:l%2=j) (node:e=1→y=(if 0<g then 1 else 0)∧j=(if 0<G then 1 else 0))
    (te:T+k+3*i≥0) (ke:k%2=0) (ps:0≤P+d) (pd:d≤P) (pe:(P+d)%2=0)
    (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P)
    (lower:l+o+2*min R T≤0)
    (hp:0≤k-l-d+o-a%2+5*i+P) (rt:(R+T)%2=0) (qt:(θ+T-a)%2=0)
    (yd0:0≤yd)
    (loc1:(0<g→yd=0∧y=e)∧(0<yd→y=0))
    (loc2:(0<G→zd=0∧j=e)∧(0<zd→j=0))
    (u1:l+o+2*min (yd+R) (g+T)≤0)
    (u4:d+2*min (g+zd) (G+yd)≤P)
    (one:b=1→a=1→k= -2→0≤R)
    (z0:0≤pole₀)
    (boost:b=1→(a=0∨0<m)→m+1≤k+2*i)
    (ro: -π₀-1+e≤4*R)
    (pa:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
    (sharp:0<g→m+i-e≤a+2*Q) :
    0≤k-4*l-2*a-2*d+6*o+14*i-2*b+10*P := by
  have si:0≤ i∧i≤e∧e≤1:=by have h:=p.site; clear * - h;omega
  have ha:=p.leading
  have hh:=p.middle
  have hf:=p.factor
  have hw:=p.wronskian
  have hm:=p.plane
  have mu:=p.plane_upper
  have hk:=p.determinant
  have hl:=p.companion
  have hy:=p.source
  have hj:=p.second_source
  have dz:=p.denominator
  have hd:=p.second_factor
  have hq:=p.second_wronskian
  have ho:=p.polar
  have hπ:=p.quartic
  have ht:=p.fourth
  have h41:=logarithm41 p g0 gp te pd ps pe pp par sharp
  have hx:=p.nonzero_cross_add6430 par
  have lead:=p.leading_odd
  have hr:=p.polar_lower
  have hb:0≤P:=by clear * - pd ps;omega
  have kp:m≤k+2*i:=by clear * - hk;omega
  by_contra! fail
  have cheap:0<2*y+4*(l-2*i)-(k+2*i)-2*(P+d)-8*P-2*j-2*(h+i):=by
    linarith only [fail,hf,hd,bs.2]
  by_cases sm:l≤2*i
  · have fix : o=0 ∧ h= -i ∧ a=1+i ∧ k= -2*i ∧ m=0 ∧ l=2*i:=by
      clear * - sm cheap hm kp ps hb pd hj hy ke hd hf hh si
      omega
    clear * - fix hπ ro ht si lower qt rt hw
    omega
  have act:l≤2*m-θ+2*i:=by clear * - hl sm;omega
  have mp:0<m:=by clear * - act sm mu;omega
  have k2:2≤k+2*i:=by clear * - kp mp ke;omega
  have lim:2*P<l-2*i:=by clear * - cheap k2 hj ps hy hh;omega
  have far:0<l+o+2*R:=by
    clear * - lim pp hw hh mu mp
    omega
  have ll:l+o+2*(g+T)≤0:=by clear * - u1 far yd0;omega
  have q : 2*min g G+d≤P:=by clear * - u4 yd0 dz;omega
  have sg:0<g→y=e:=fun H=>(loc1.1 H).2
  have sG:0<G→j=e:=fun H=>(loc2.1 H).2
  have pa':=p.parity37 mp
  have bo:=fun t:b=1=>boost t (Or.inr mp)
  have dd: -i≤d:=by clear * - hh hf hd hj hy ha si;omega
  have kb:m+b≤k+2*i:=by clear * - bs si bo kp;by_cases h:b=1 <;> omega
  clear * - si ha hh hf hw mu hy hj hd hq ho act mp lim q sg sG bs g0 gp par ke ps pd pe pp sharp node pa fail dd kb
  by_cases polar:θ-m<(m+1)/2
  · have hh0:=ho polar
    have shP: o+m+y-h-i≤2*P ∨ m+(m+1)/2+y-2*g-1≤2*P:=by
      clear * - hh0 hw hf pp
      by_cases pos:0<θ-(m+1)/2-h-i
      · right
        have c:2*((max 0 (θ-(m+1)/2-h-i)+1)/2)≤θ-(m+1)/2-h-i+1:=by clear * - pos;omega
        omega
      left
      have c:(max 0 (θ-(m+1)/2-h-i)+1)/2=0:=by clear * - pos;omega
      rw [c] at pp;omega
    have shQ:j-a+m+i≤4*G ∨ m+(m+1)/2+e-2*d-1≤4*G+2*g:=by
      clear * - hh0 hw hd pa hq
      by_cases pos:0<θ-(m+1)/2-a-e+i
      · right
        have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by clear * - pos;omega
        omega
      left
      have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos;omega
      rw [c] at pa;omega
    clear pp pa ho hh0
    by_cases gL:g≤G
    · clear shQ
      grind (liaSteps:=5000) -ring
    have gt:0<g:=by clear * - gL gp;omega
    have y0:=sg gt
    have pay:=sharp gt
    rw [min_eq_right (le_of_not_ge gL)] at q
    have je:e=1→G=0→j=0:=by
      intro ee gz
      have:=(node ee).2
      simpa [gz] using this
    clear node
    clear sharp sg
    rcases shP with u|u
    · rcases shQ with v|v <;> grind (liaSteps:=2500) -ring
    have d0:6*d+4*j+2*i-b<4:=by
      linarith only [u,act,kb,hw,hd,hh,hf,fail,pay,hq,q,y0,show m≤2*((m+1)/2) by clear * - mp;omega]
    have dj:(d=0 ∧ j=0) ∨ (d= -1 ∧ j=1 ∧ i=1):=by
      clear * - d0 si bs ha hh hf hd hj hy dd
      omega
    clear g0 dd
    rcases dj with ⟨d0,j0⟩|⟨d0,j0,i1⟩
    · by_cases ee:e=1
      · have gz:G=0:=by clear * - sG ee gp j0;omega
        rcases shQ with v|v <;> by_cases it:i=0 <;> omega
      have ez:e=0:=by clear * - si ee;omega
      have ar:a=0:=by clear * - hh ha hf hd d0 j0 ez si y0;omega
      rcases shQ with v|v <;> omega
    · rcases shQ with v|v <;> omega
  clear pp pa ho
  by_cases gL:g≤G <;> grind (liaSteps:=5000) -ring

private theorem log51 (p:Rows) (bs:0≤b∧b≤ i) (g0:0≤g) (gp:0≤G)
    (par:l%2=j) (node:e=1→y=(if 0<g then 1 else 0)∧j=(if 0<G then 1 else 0))
    (te:T+k+3*i≥0) (ke:k%2=0) (ps:0≤P+d) (pd:d≤P) (pe:(P+d)%2=0)
    (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P)
    (lower:l+o+2*min R T≤0)
    (hp:0≤17*k-6*l-14*pole₀+3*a+7*d-2*o-a%2+62*i+2*V+3*P)
    (rt:(R+T)%2=0) (simple: -((θ+T-a)%2)≤V)
    (ord:min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2)-(θ+T-a)≤V)
    (yd0:0≤yd)
    (loc1:(0<g→yd=0∧y=e)∧(0<yd→y=0))
    (loc2:(0<G→zd=0∧j=e)∧(0<zd→j=0))
    (u1:l+o+2*min (yd+R) (g+T)≤0)
    (u4:d+2*min (g+zd) (G+yd)≤P)
    (one:b=1→a=1→k= -2→0≤R)
    (z0:0≤pole₀)
    (boost:b=1→(a=0∨0<m)→m+1≤k+2*i)
    (ro: -π₀-1+e≤4*R)
    (pa:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
    (sharp:0<g→m+i-e≤a+2*Q) :
    0≤6*k-5*l-6*pole₀+6*a+3*o+34*i-12*b+6*P+6*V := by
  have si:0≤ i∧i≤e∧e≤1:=by have h:=p.site; clear * - h;omega
  have ha:=p.leading
  have hh:=p.middle
  have hf:=p.factor
  have hw:=p.wronskian
  have hm:=p.plane
  have mu:=p.plane_upper
  have hk:=p.determinant
  have hl:=p.companion
  have hy:=p.source
  have hj:=p.second_source
  have dz:=p.denominator
  have hd:=p.second_factor
  have hq:=p.second_wronskian
  have ho:=p.polar
  have hr:=p.polar_lower
  have hπ:=p.quartic
  have ht:=p.fourth
  have hz:=p.second_companion
  have hpar:=p.parity37
  have hab:=p.leading_odd
  have hx:=p.nonzero_cross_add6430 par
  have hwit : ∃ t:ℤ, 0≤t ∧ P=d+2*t:=by
    refine ⟨(P-d)/2,?_⟩
    clear * - pd pe
    omega
  obtain ⟨t,tn,et⟩:=hwit
  have hnc:=p.nonzero_cross P t tn et pp
  have hc:=Companion32.rowNonzero p bs g0 gp node par z0 (fun hv hz=>boost hv (.inl hz)) P t tn et pp
  have h41:=logarithm41 p g0 gp te pd ps pe pp par sharp
  have h48:=location48 p g0 gp te pd ps pe pp par node sharp
  obtain ⟨a47,c47⟩:=logarithm p g0 gp ke te bs (fun b z=>boost b (.inl z)) par lower rt simple ord
  have kn:m≤k+2*i:=by clear * - hk;omega
  have ap:a%2≤a:=by clear * - ha;omega
  have vv: -1≤V:=by clear * - simple;omega
  have lo:0≤P:=by clear * - ps pd;omega
  have st:d+2*min g G≤P:=by clear * - u4 yd0 dz;omega
  have sg:0<g→y=e:=fun H=>(loc1.1 H).2
  have sG:0<G→j=e:=fun H=>(loc2.1 H).2
  clear u4 loc1 loc2
  have zl:4*pole₀≤π₀+1:=by
    by_cases pos:0<pole₀
    · have h:=(hz pos).2
      clear * - h dz hj ht
      omega
    clear * - pos hπ si ha
    omega
  have de : -i≤o:=by clear * - hf hh ha hy si;omega
  have ss : 0≤θ:=by clear * - hm mu;omega
  by_contra! fail
  have jt:l≤2*i→l+j≤2*i:=by clear * - par hj;omega
  have cap:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hπ;omega
  have kb:m+b≤k+2*i ∨ (b=1 ∧ i=1 ∧ m=0 ∧ k= -2 ∧ 0<a):=by
    clear * - boost kn hm si bs ha
    by_cases h:b=1
    · by_cases z:a=0∨0<m
      · have:=boost h z;omega
      omega
    omega
  by_cases sm:l≤2*i
  · have l0:=jt sm
    have zz:pole₀≤m+i:=by
      clear * - fail kb cap zl si hm bs hd l0 ps ha vv hj
      rcases cap with c|c <;> omega
    have fix : V= -1 ∧ j=0 ∧ P=0 ∧ d=0 ∧ l=2*i ∧ pole₀=m+i ∧
        ((a=0 ∧ k+2*i=m+i ∧ b=i) ∨ (a=1 ∧ b=1 ∧ i=1 ∧ m=0 ∧ k= -2)):=by
      clear * - fail kb si bs hd l0 ps ha vv hj zz par hf hh hy lo pd
      rcases kb with c|c <;> omega
    by_cases zp:0<pole₀
    · have tr : -m-i≤T:=by clear * - fix cap ht hm si zp;omega
      have loR : -m-2*i-2*a≤4*R:=by clear * - hr mu hm;omega
      have nr : -zd-R<pole₀:=by
        clear * - fix zp dz loR one si hm
        rcases fix.2.2.2.2.2.2 with c|c
        · omega
        have:=one c.2.1 c.1 c.2.2.2.2
        omega
      have z:=(hz zp).1
      clear * - fix tr nr z gp simple hw hd ke
      omega
    clear * - fix zp z0 hm si hd a47
    omega
  have act:l≤2*m-θ+2*i:=by clear * - sm hl;omega
  have mp:0<m:=by clear * - sm act mu;omega
  have kb:m+b≤k+2*i:=kb.resolve_right (by omega)
  have dd: -i≤d:=by clear * - hh hf hd hj hy ha si;omega
  have cost: V-pole₀≥ -1 ∨ V-pole₀≥R ∨
      2*(V-pole₀)≥2*G+k-2*θ-2 ∨ V-pole₀≥G+R-g-(θ+R-a-g)%2 ∨
      (V-pole₀=R-1 ∧ (l+k≤θ ∨ l+o+2*R≤0)):=by
    by_cases z:0<pole₀
    · rcases le_max_iff.mp (hz z).1 with near|far
      · have small:V-pole₀≥R-1:=by clear * - near vv dz;omega
        by_cases high:V-pole₀≥R
        · exact .inr (.inl high)
        have vo:V= -1:=by clear * - near high dz vv;omega
        refine .inr (.inr (.inr (.inr ⟨by clear * - small high;omega,?_⟩)))
        by_cases early:l+o+2*R≤0
        · exact .inr early
        left
        have late:l+o+2*(g+T)≤0:=by clear * - early yd0 u1;omega
        clear * - vo late early hw ord ke
        omega
      clear * - far ord ke
      omega
    clear * - z vv;omega
  have budget: -4*m+5*θ+6*a+3*o+12*i-6*b+6*P+6*(V-pole₀)<0:=by
    clear * - fail act kb
    linarith
  have fee:a≤4*d+2*j+y+i:=by clear * - hh hf hd;omega
  have ce:m≤2*((m+1)/2):=by clear * - mp;omega
  by_cases polar:θ-m<(m+1)/2
  · have hh0:=ho polar
    have shP: o+m+y-h-i≤2*P ∨ m+(m+1)/2+y-2*g-1≤2*P:=by
      clear * - hh0 hw hf pp
      by_cases pos:0<θ-(m+1)/2-h-i
      · right
        have c:2*((max 0 (θ-(m+1)/2-h-i)+1)/2)≤θ-(m+1)/2-h-i+1:=by clear * - pos;omega
        omega
      left
      have c:(max 0 (θ-(m+1)/2-h-i)+1)/2=0:=by clear * - pos;omega
      rw [c] at pp;omega
    have shQ:j-a+m+i≤4*G ∨ m+(m+1)/2+e-2*d-1≤4*G+2*g:=by
      clear * - hh0 hw hd pa hq
      by_cases pos:0<θ-(m+1)/2-a-e+i
      · right
        have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)≤θ-(m+1)/2-a-e+i+1:=by clear * - pos;omega
        omega
      left
      have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos;omega
      rw [c] at pa;omega
    clear * - budget fee ce sm mp si kb ha hh hf hw mu hy hj hd hq act st sg sG bs g0 gp par ke ps pd pe sharp node fail dd cost shP shQ hh0 polar
    by_cases gL:g≤G
    · rw [min_eq_left gL] at st
      have base: -4*m+11*θ-3*j+6*a+12*i-6*b+6*(V-pole₀)+6*(k+2*i-m-b)<0:=by
        linarith only [fail,act,st,hw,hd]
      have tight (h:V-pole₀≥R-1):2*θ=m ∧ i=0 ∧ a=j ∧ b=0 ∧ k=m:=by
        have cut:7*(2*θ-m)+3*a+9*i-6*b+6*(k+2*i-m-b)<6+3*j:=by
          linarith only [h,hh0,base]
        have eq:2*θ=m ∧ i=0 ∧ b=0 ∧ k=m:=by
          clear * - cut kb mu ha hj si bs ke
          by_cases it:i=0 <;> by_cases eq:2*θ=m <;> omega
        clear * - eq cut hj ha hh0 hd hw
        rcases hj with z|z <;> omega
      clear sharp hq shP
      rcases cost with c|c|c|c|c
      · have th:θ≤2:=by clear * - base c mu ha si bs kb hj;omega
        clear * - base th c mu ha si bs kb ke hw hd hj mp hh0
        by_cases js:j=0 <;> by_cases it:i=0 <;> by_cases mt:m=1 <;> omega
      · clear * - base c hh0 mu ha si bs kb hw hd hj
        by_cases js:j=0 <;> omega
      · clear * - base c mu ha si bs kb gp ke hw hd hj mp hh0
        by_cases js:j=0 <;> by_cases it:i=0 <;> omega
      · have fix:=tight (by clear * - c gL;omega)
        have geg:g=G:=by clear * - fix base c hh0 gL;omega
        have dj:d=0 ∧ j=0:=by
          clear * - fix geg shQ hd hw dd hj si
          rcases shQ with q|q <;> omega
        clear * - fix dj geg hh0 c base hw hd
        omega
      have fix:=tight (by clear * - c;omega)
      clear * - fix c hh0 hw hd hj mp fail st dd sm
      rcases c.2 with u|u <;> omega
    have gt:0<g:=by clear * - gL gp;omega
    have pay:=sharp gt
    have ye:=sg gt
    rw [min_eq_right (le_of_not_ge gL)] at st
    clear sg sharp
    have pay':m+i-e≤a+2*d+4*G:=by clear * - pay hq;omega
    clear pay hq
    rcases cost with c|c|c|c|c
    · grind (liaSteps:=1800) -ring
    · grind (liaSteps:=1800) -ring
    · by_cases it:i=0 <;> grind (liaSteps:=1800) -ring
    · have rem:(θ+R-a-g)%2≤1:=by omega
      have cut:10*(g-G)+14*d+11*j-4*a+16*i-6*b-7*e<6:=by
        linarith only [c,hh0,budget,st,hw,hd,pay',rem]
      by_cases dn:d<0
      · have fix:d= -1 ∧ i=1 ∧ j=1 ∧ a=0:=by clear * - dn fee ha dd si hj hy;omega
        grind (liaSteps:=2000) -ring
      rcases shP with u|u
      · have endp:10*(g-G)+8*d+8*j+2*a+10*i-6*b-4*e<6:=by
          linarith only [c,hh0,budget,hw,hd,hf,pay',rem,u]
        clear * - endp dn hj ha si bs gL
        omega
      have endp:8*(g-G)+34*d+22*j+a+e+23*i-12*b<18:=by
        linarith only [c,hh0,budget,hw,hd,pay',rem,u,ce,ye]
      have fix:d=0 ∧ j=0 ∧ i=0 ∧ G=0:=by
        clear * - endp cut dn hj ha si bs gL sG gp fee ye
        by_cases pos:0<G
        · have:=sG pos;omega
        omega
      clear * - fix pay' hh0 hw hd si ha fee ye mp gL polar kb pe fail act c bs gp st
      omega
    rcases c.2 with u|u <;> by_cases it:i=0 <;> grind (liaSteps:=1800) -ring
  have lp:m-2*i-2*a≤4*R:=by clear * - polar hr;omega
  clear * - budget fee ce sm mp si kb ha hh hf hw mu hy hj hd hq act st sg sG bs g0 gp par ke ps pd pe sharp node fail dd cost lp polar
  by_cases gL:g≤G
  · grind (liaSteps:=2500) -ring
  have gt:0<g:=by clear * - gL gp;omega
  have pay:=sharp gt
  have ye:=sg gt
  rw [min_eq_right (le_of_not_ge gL)] at st
  clear sg sharp
  rcases cost with c|c|c|c|c
  · grind (liaSteps:=2500) -ring
  · grind (liaSteps:=2500) -ring
  · grind (liaSteps:=2500) -ring
  · have d0:d≤0:=by clear * - budget c lp st hw hd hj gp polar ha si bs mp;omega
    by_cases it:i=0 <;> grind (liaSteps:=2500) -ring
  grind (liaSteps:=2500) -ring

end

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom

private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

def score (route:Case) (k l pole₀ a d o z i b P V:ℤ):ℤ:=
  match route with
  | .product=> 2*k-8*d+5*o+8*i+2*P+2*V
  | .flat=> k-4*l-2*a-2*d+6*o+14*i-2*b+10*P
  | .logarithm=> 6*k-5*l-6*pole₀+6*a+3*o+34*i-12*b+6*P+6*V

def scoreB (route:Case) (k l pole₀ a d o z i b P V:ℤ):ℤ:=
  4*k-l-4*pole₀+a+d-z+14*i+P

theorem site {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<475595)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn:A.P≠0) (x:L):
    let k:=ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
    let l:= -ord x (ext (nativeShiftedQuotient s q r))
    let pole₀:=max 0 (-ord x (ext (A.secondPhi B)))
    let i:=squarePolarAllowance D x
    let a:=ord x (ext (planeMap (D.gj 2)))
    let d:=ord x (ext B.next)
    let o:=ord x (ext A.layer.next)
    let b:=orderOneCredit D x
    let g:=ord x (ext (planeMap A.G))
    let θ:=ord x (ext (planeMap q))
    ∀ (t:Case) (v:ℤ),k%2=0 →
      t.point k θ a g (ord x (ext R)) (ord x (ext T)) v →
      0≤score t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v ∧
      0≤scoreB t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v:=by
  obtain ⟨e,m,piBound,data,pa47,ro51,sharp41,me,pay,node,boost⟩:=native_alpha_companion_order_rows40 A B p0 bn qn r p2 q2 r2
    Rn Tn Φn norm width cap primitive x
  have phin:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
  have ueq:=congrArg ext (A.shifted_eq r p2 q2 r2 norm)
  rw [map_mul,map_pow] at ueq
  have uord:=congrArg (ord x) ueq
  rw [ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
  have bs:=one_allowance6430 D x
  have fact:=data.second_factor
  have src:=data.second_source
  have g0:0≤ord x (ext (planeMap A.G)):=by rw [extended_polynomial_order];positivity
  have par:(-ord x (ext (nativeShiftedQuotient s q r)))%2 =
      ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
    clear * - fact src uord
    omega
  have cross:=A.cross_eq B
  have Wn:ext (planeMap (A.cross B))≠0:=by
    intro z
    have aux:=congrArg ext cross
    simp only [map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
    exact (_root_.map_ne_zero ext).mpr Pn aux
  have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
    have h:=congrArg ext cross
    simp only [map_mul,map_pow] at h
    rw [h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
    rfl
  have pos:0≤ord x (ext (planeMap (A.cross B))):=by rw [extended_polynomial_order];positivity
  have g1:0≤ord x (ext (planeMap (A.secondG B))):=by
    rw [extended_polynomial_order];positivity
  have nn:=A.cross_order_nonnegative bn x Pn
  have f0:=(A.factor_orders bn x).1
  have te:ord x (ext T)+(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)+
      3*squarePolarAllowance D x≥0:=by
    have low:=native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
    change max 0 (-ord x (ext T))+4*alphaThreeCredit D x ≤
      ord x (ext (nativeDeterminantValue p q r))+3*squarePolarAllowance D x at low
    clear * - low
    omega
  have lower: -ord x (ext (nativeShiftedQuotient s q r))+ord x (ext A.layer.next)+
      2*min (ord x (ext R)) (ord x (ext T))≤0:=by
    have fn:planeMap A.G≠0:=by
      intro z
      have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
      exact nz _ qn (by rw [h,z,zero_pow (by decide),mul_zero])
    have dn:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
    have gn:=(_root_.map_ne_zero ext).mpr fn
    have rn:=(_root_.map_ne_zero ext).mpr Rn
    have tn:=(_root_.map_ne_zero ext).mpr Tn
    have eq:ext A.phi=ext (planeMap A.layer.den)*ext R+ext (planeMap A.G)*ext T:=by
      rw [NativeAlphaData.phi,map_add,map_mul,map_mul]
    have z0:0≤ord x (ext (planeMap A.layer.den)):=by rw [extended_polynomial_order];positivity
    have h:=min_le_ord_add x (mul_ne_zero dn rn) (mul_ne_zero gn tn)
      (show ext (planeMap A.layer.den)*ext R+ext (planeMap A.G)*ext T≠0 by rwa [←eq])
    rw [←eq,ord_mul x dn rn,ord_mul x gn tn] at h
    clear * - uord h z0 g0
    omega
  have nx (u:K[X]) (h:u≠0) : ext (planeMap u)≠0 := (_root_.map_ne_zero ext).mpr (nz u h)
  have fn:planeMap A.G≠0:=by
    intro z
    have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
    exact nz _ qn (by rw [h,z,zero_pow (by decide),mul_zero])
  have gn:=(_root_.map_ne_zero ext).mpr fn
  have Gn:=nx _ (A.second_G_degree B bn width).1
  have dn:=nx _ A.layer.den_ne
  have zn:=nx _ B.den_ne
  have rn:=(_root_.map_ne_zero ext).mpr Rn
  have tn:=(_root_.map_ne_zero ext).mpr Tn
  have cn:=nx _ (C_ne_zero.mpr A.gamma_ne)
  have c0:=extended_constant_order x A.gamma
  have yd:0≤ord x (ext (planeMap A.layer.den)):=by rw [extended_polynomial_order];positivity
  have M0:0≤ord x (ext (planeMap Ndom)):=by rw [extended_polynomial_order];positivity
  have MN:=nx Ndom (fun h => (by decide : (0:ℕ) ≠ 2097152)
    (by simpa only [h,natDegree_zero] using B6407ExteriorNative.locator_degree))
  have loc1:=locator51 x MN cn dn (nx A.Y (alphaY_separable A.layer.coprime).ne_zero) gn
    (by
      have t:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
      simpa only [map_mul,map_add,map_pow] using congrArg (fun w=>ext (planeMap w)) t)
    c0 M0 yd g0 data.source
  have loc2:=locator51 x MN cn zn (nx _ (alphaY_separable B.coprime).ne_zero) Gn
    (by
      have t:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
      simpa only [map_mul,map_add,map_pow] using congrArg (fun w=>ext (planeMap w)) t)
    c0 M0 data.denominator g1 data.second_source
  rw [me] at loc1 loc2
  have pair1:=ord51 x (mul_ne_zero dn rn) (mul_ne_zero gn tn) phin
    (by rw [NativeAlphaData.phi,map_add,map_mul,map_mul])
  rw [ord_mul x dn rn,ord_mul x gn tn] at pair1
  have pair3:=ord51 x (mul_ne_zero gn zn) (mul_ne_zero Gn dn) (mul_ne_zero cn Wn)
    (by simpa only [map_add,map_mul] using congrArg (fun w=>ext (planeMap w)) (A.cross_locator B))
  rw [ord_mul x gn zn,ord_mul x Gn dn,ord_mul x cn Wn,c0,zero_add] at pair3
  dsimp only
  intro t v ke pt
  have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear * - order;omega
  have ps:0≤ord x (ext A.P)+ord x (ext B.next):=by
    have low:0≤squarePolarAllowance D x∧squarePolarAllowance D x≤1:=by
      unfold squarePolarAllowance;split <;> omega
    clear * - fact f0 nn src pe low
    omega
  have pd:ord x (ext B.next)≤ord x (ext A.P):=by clear * - order pos;omega
  have price:=logarithm41 data g0 g1 te pd ps pe (pay Pn) par sharp41
  have gain:=location48 data g0 g1 te pd ps pe (pay Pn) par node sharp41
  cases t with
  | product=>
    have hp:=product data te ke pe (pay Pn) pt
    exact ⟨hp,gain⟩
  | flat=>
    have hp:=flat data te ps pe (pay Pn) lower pt.1 pt.2
    refine ⟨?_,gain⟩
    exact flat51 data bs g0 g1 par node te ke ps pd pe (pay Pn) lower hp pt.1 pt.2 yd loc1 loc2
      (by have h:=pair1.1;clear * - uord h;omega)
      (by have h:=pair3.1;clear * - order h;omega)
      (one_regular39 A qn r p2 q2 r2 Rn x) (le_max_left _ _) boost ro51 pa47 sharp41
  | logarithm=>
    obtain ⟨A47,C47⟩:=logarithm data g0 g1 ke te bs (fun b z=> boost b (.inl z)) par lower pt.1 pt.2.1 pt.2.2
    have hp:=logarithm47 data ke g0 g1 te ps pd pe pt.2.1 pt.2.2 pa47
      (fun hv=> (node hv).2) sharp41 (by linarith only [A47,bs.1]) price C47
    refine ⟨?_,gain⟩
    exact log51 data bs g0 g1 par node te ke ps pd pe (pay Pn) lower hp pt.1 pt.2.1 pt.2.2 yd loc1 loc2
      (by have h:=pair1.1;clear * - uord h;omega)
      (by have h:=pair3.1;clear * - order h;omega)
      (one_regular39 A qn r p2 q2 r2 Rn x) (le_max_left _ _) boost ro51 pa47 sharp41

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

