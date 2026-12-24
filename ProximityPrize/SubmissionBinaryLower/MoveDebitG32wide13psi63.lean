import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem yz63_psi {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .psi) H t z L xT yW):
  (t=0 → 0≤yW) ∧
  (4*t=H → -3*H≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → 4*H+24*(t)≤yW):=by
 simp only[Zero,TSpec62,psiSpec] at w
 omega
private theorem yf63_psi {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .psi).low*H+(TSpec62 .psi).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H+4*(t)≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,psiSpec] at w
 omega
private theorem yn63_psi {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .psi) G H a r w i L xT yW):
  (G=H → 6*H-12*(r+i)≤yW) ∧
  (2*H≤G → 8*G-14*(r+i)-2*H≤yW):=by
 obtain ⟨M,choice,_,_,_,rest,one⟩:=f
 simp only[TSpec62,psiSpec] at rest one
 constructor
 ·intro eq
  specialize one eq
  omega
 intro lo
 specialize rest (by omega)
 omega
private theorem ym63_psi {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .psi) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → -4*H≤yW) ∧
  (4*t=4*H → -2*H≤yW) ∧
  (4*t=5*H → 0≤yW) ∧
  (4*t=6*H → -3*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,psiSpec] at w
 omega
theorem debitG32wide13psi:MixRules62 .psi 32 ⟨471606958165,471606958165,-376826602879,118713711134,256556729912,-375270439945,-92087268166,0,23600070080,456448205917,6827472369,56185950704,-131152235885,0,12826051757,0,2618141105⟩ 9380793187:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  obtain ⟨yy0,yy1,yy8,yy10⟩:=yz63_psi h.q.hH h.cz mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·have rk:b-i≤k:=by
    have h1:=h.q.hv
    have h2:=h.q.hr
    have h3:=h.bi
    have h4:=h.so
    clear * - t h1 h2 h3 h4
    omega
   have mx:=yy0 t
   linarith only[h.b0,l,ezr,erz,ut,re,t,h.pay.pos,mx,h.q.hi,h.q.hv.1,h.q.hc,y,h.so]
  ·have mx:=yy1 t
   rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.pay.pos,h.q.hi,h.q.hc,h.q.hL,pp1,lev,h.q.ha,erz,t,y,mx,h.q.hr,h.q.hv.1,um,h.q.he.1]
   ·linarith only[h.q.he.2,h.q.hv.2,h.q.hi,h.q.hL,um,mx,re,t,h.q.hc,A,rb,y,h.limit,pp1,lev]
   ·linarith only[pp0,ut,h.q.hc,t,h.q.hi,h.q.hL,y,h.q.he.1,mx,h.q.hr,erz,pp3,h.q.hv.1,h.limit,lev]
   ·linarith only[y,erz,h.q.hv.1,A,h.q.hi,ezr,t,mx,h.q.hc,pp3,h.limit,h.q.hL,h.q.hr,lev,re]
   ·linarith only[y,pp3,h.q.hc,h.q.he.1,erz,h.q.hv.2,pp0,h.q.ha,mx,h.q.hv.1,h.q.hL,ut,az,t,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[h.q.hc,erz,t,y,pp3,h.limit,re,mx,h.q.hi,pp0,lev,h.pay.common63,h.q.hL,ut,bx0t0]
    ·linarith only[bx0t0,h.q.hL,t,y,h.q.hi,A,h.q.hc,pp3,h.q.he.1,mx,un,erz,ezr,bx0t1,lev]
   ·linarith only[h.limit,erz,y,h.pay.floor,h.q.hi,h.q.hL,h.q.hc,un,A,ezr,t,h.pay.common63,mx,lev,pp3]
  ·have mx:=yy8 (by clear * - t lev;omega)
   rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[t,lev,h.q.he.1,h.q.hi,um,h.q.hc,pp1,h.pay.pos,h.q.hr,h.q.hv.1,h.q.ha,erz,mx,h.q.hL,y]
   ·linarith only[A,h.q.hc,h.q.hL,t,rb,y,h.q.he.2,mx,re,h.q.hi,h.limit,pp1,um,h.q.hv.2,lev]
   ·linarith only[h.q.hL,pp3,y,h.so,h.q.hc,mx,h.limit,h.q.hr,erz,ut,t,h.q.hv.1,h.b0,lev,h.q.hi,pp0]
   ·linarith only[erz,mx,h.q.hr,h.q.hi,h.q.he.2,ezr,A,y,pp3,h.q.hL,h.q.hv.1,h.q.hc,t,h.limit,lev]
   ·linarith only[erz,t,h.q.hL,ut,h.q.hv.2,av,mx,h.q.hc,h.q.he.1,y,h.q.hv.1,pp3,A,az,lev]
   ·linarith only[y,mx,h.so,h.q.hi,h.b0,h.q.hL,h.q.hv.2,t,h.q.hc,h.q.he.2,re,ut,pp0,h.limit,pp3,lev]
   ·linarith only[h.q.hc,pp3,h.limit,h.q.hL,mx,erz,un,y,ezr,A,h.q.he.2,h.q.hv.2,h.q.hi,t,lev]
  ·have mx:=yy8 (by clear * - t lev;omega)
   linarith only[A,h.q.hc,h.q.he.2,rb,erz,h.q.hv.1,h.q.hL,y,t,h.q.hr,um,mx,h.q.hv.2,lev]
  ·have mx:=yy10 t
   linarith only[h.q.hL,mx,h.q.hi,h.so,kwz,h.b0,A,h.q.he.2,t,y,um,h.q.hv.2,h.pay.pos,h.q.hc,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  obtain ⟨yy11,yy13⟩:=yf63_psi h.q.hH mix
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,hi,y⟩|⟨t,hi,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·have mx:=yy11 t
    linarith only[h.q.hK,h.b0,s0,y,hg,um,h.q.hv.2,h.q.hi,A,h.so,h.pay.pos,h.q.hc,mx,h.q.he.1,lev,h.q.hL]
   ·have mx:=yy11 t
    linarith only[um,h.q.hL,h.pay.pos,h.q.hc,h.q.ha,h.so,t,s0,h.q.hv.1,ie,h.q.hi,A,h.b0,y,mx,hg,lev]
  ·rcases hf with s0|s0
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[h.pay.pos,hg,mx,h.so,s0,h.b0,h.q.hv.2,h.q.hc,A,h.q.hL,h.q.he.1,t,y,um,h.q.hi,lev]
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[t,A,h.so,h.q.hv.1,mx,um,h.q.hi,h.b0,h.q.hc,y,h.q.hL,ie,hg,s0,h.pay.pos,h.q.ha,lev]
  ·rcases hf with s0|s0
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[h.q.hv.2,h.q.hc,h.q.he.1,y,A,um,s0,t,h.pay.pos,hg,mx,h.q.hi,h.b0,h.so,h.q.hL,lev]
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[h.q.he.1,av,s0,h.q.hi,hg,ie,hw,mx,y,ut,h.q.hc,h.pay.pos,h.b0,h.q.hL,gr,h.so,lev]
  ·rcases hf with s0|s0
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[hg,y,h.q.hc,s0,t,h.q.he.1,A,h.pay.floor,h.q.ha,hw,um,h.q.hL,mx,h.q.hi,h.q.hv.2,lev]
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[h.q.hc,A,gr,hg,h.q.he.1,h.q.hv.2,h.q.ha,mx,h.pay.floor,h.q.hL,hw,y,t,um,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[hg,h.q.ha,t,s0,h.q.hc,A,h.pay.floor,mx,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,y,um,lev,hw]
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[um,h.q.hv.2,hg,gr,mx,h.pay.floor,h.q.ha,A,h.q.hi,hw,h.q.hL,t,h.q.hc,y,h.q.he.1,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨yy21,yy28⟩:=yn63_psi h.q.hH h.q.ha h.q.hr h.q.hi h.q.hv.1 hs mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·have mx:=yy21 g
     linarith only[s0,h.q.hi,h.so,A,h.q.hv.1,h.q.hc,um,h.pay.pos,lmu,t,h.b0,h.q.ha,mx,hk,h.q.he.1,hg,y,lev]
    ·have mx:=yy21 g
     linarith only[A,hg,t,h.q.hc,h.b0,h.q.hv.2,mx,h.pay.pos,h.so,h.q.hi,h.q.he.1,um,hk,y,s0,lmu,lev]
   ·rcases nu with s0|s0
    ·have mx:=yy21 g
     linarith only[h.b0,A,h.q.he.1,t,mx,h.q.hc,l,y,h.pay.pos,h.q.hv.1,h.q.hi,hk,h.q.ha,um,h.so,s0,hg,lev]
    ·have mx:=yy21 g
     linarith only[t,h.q.he.1,hk,hg,um,h.q.hi,A,s0,y,mx,h.so,h.b0,h.pay.pos,h.q.hv.2,h.q.hc,l,lev]
   ·rcases nu with s0|s0
    ·have mx:=yy21 g
     linarith only[lmu,mx,A,h.so,h.q.ha,h.q.he.1,hg,s0,hk,y,h.q.hc,t,h.b0,h.q.hi,h.q.hv.1,um,h.pay.pos,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·have mx:=yy21 g
      linarith only[s1,h.q.hc,t,h.q.hi,hk,y,h.b0,h.q.he.1,mx,h.pay.pos,h.so,lmu,hg,um,s0,A,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      have mx:=yy21 g
      linarith only[mx,s0,y,h.q.hc,lmu,h.b0,hg,h.q.hi,A,h.so,s16,s15,hk,s1,t,h.pay.pos,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·have mx:=yy21 g
     linarith only[hk,h.q.hc,g,h.pay.pos,h.so,s0,h.q.hi,y,h.q.hr,ut,h.q.he.1,mx,l,uk,h.b0,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     have mx:=yy21 g
     linarith only[h.q.hi,s06,s05,s07,h.pay.pos,h.so,h.b0,y,A,l,mx,hk,g,h.q.hc,s0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·have mx:=yy28 g
    linarith only[hL,mx,hk,h.q.ha,s0,h.q.hi,cm,lmu,g,h.b0,h.q.hv.1,h.pay.pos,ut,h.q.he.1,y,av,h.so,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·have mx:=yy28 g
     linarith only[s0,h.pay.pos,mx,um,g,h.q.he.1,lmu,h.q.hi,s1,cm,h.so,hk,y,h.q.hv.2,A,h.b0,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·have mx:=yy28 g
      linarith only[h.q.he.1,s21,h.q.hi,h.q.hr,h.pay.pos,A,g,mx,hk,h.b0,y,s1,s0,um,h.q.hv.2,h.so,lev]
     ·have mx:=yy28 g
      linarith only[h.b0,y,h.q.hr,hk,h.q.he.1,um,s1,mx,h.so,h.q.hv.2,h.pay.pos,h.q.hi,A,s2,s0,cm,lev]
     ·have mx:=yy28 g
      linarith only[A,hk,h.q.hi,h.q.he.1,h.q.hv.2,s0,s21,mx,h.so,s2,h.b0,y,s1,h.pay.pos,h.q.hr,um,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   obtain ⟨yy30,yy33,yy35,yy36,yy46,yy76⟩:=ym63_psi h.q.hH (mainY g)
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hv.2,h.b0,h.so,hg,t,h.q.ha,high.eq,hw,h.q.hv.1,lev]
   ·linarith only[hg,h.q.ha,t,h.q.hv.2,h.b0,hw,h.so,high.eq,lev,h.q.hv.1]
   ·have mx:=yy30 (by clear * - t lev;omega)
    linarith only[l,ie,hg,h.q.hv.1,h.q.hc,y,hw,high.eq,mx,t,h.pay.pos,h.b0,h.so,um,A,h.q.ha,lev]
   ·have mx:=yy33 t
    rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.q.hL,h.q.hv.1,h.pay.pos,mx,high.eq,h.q.ha,h.q.hi,h.so,av,pp0,hg,h.q.hc,h.q.he.1,lev,y,h.b0,t]
    ·rcases splitGap53 h.q.hp (by decide) (14) with bx0t0|bx0t0
     ·linarith only[h.q.ha,mx,high.eq,y,h.q.hL,h.q.hc,bx0t0,ut,lev,h.pay.pos,pp0,t,la,h.q.hv.1,h.so,hg,h.b0]
     ·linarith only[t,h.so,g,h.q.hL,h.q.hi,bx0t0,h.b0,h.q.hv.2,y,mx,h.q.he.1,h.pay.pos,h.q.hc,ut,pp0,lev]
    ·linarith only[h.so,pp2,high.eq,hg,h.q.he.2,h.q.hv.2,hw,h.b0,h.q.hv.1,t,lev]
    ·linarith only[h.q.hv.2,t,high.eq,hg,h.q.he.1,pp1,h.q.hv.1,h.b0,hw,h.so,lev]
    ·linarith only[t,high.eq,hw,h.so,pp1,h.q.he.1,h.b0,hg,h.q.hv.1,h.q.hv.2,lev]
   ·have mx:=yy35 t
    linarith only[h.q.hv.1,t,A,h.b0,l,h.q.ha,h.q.hi,h.so,h.q.hc,h.q.he.1,high.eq,y,um,mx,h.pay.pos,hg,lev]
   ·have mx:=yy36 t
    rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·have tp4:4≤T+2*u:=by have pole:=h.pay.pole;clear * - pole pp0;omega
     linarith only[h.q.ha,lev,h.q.he.1,h.q.hc,tp4,hg,h.q.hL,h.q.hi,h.q.hv.1,h.pay.pos,t,av,y,h.so,mx,h.b0,high.eq]
    ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
     ·linarith only[h.q.ha,h.q.hv.2,h.so,t,h.b0,high.eq,h.q.he.2,h.q.hv.1,hg,lev,bx0t0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with bx1t0|bx1t0
      ·rcases step53 e (0) with bx2t0|bx2t0
       ·linarith only[hg,h.q.hv.1,bx2t0,ie,h.b0,h.q.ha,bx1t0,lev,t,high.eq,h.so]
       ·linarith only[pp0,t,high.eq,h.q.hc,bx0t0,h.q.hi,h.q.hL,mx,y,la,hg,bx2t0,h.pay.pos,h.b0,ut,h.q.hv.1,lev]
      ·linarith only[h.q.hL,mx,h.q.hi,y,h.pay.pos,h.q.hv.2,bx1t0,h.b0,h.so,ut,t,g,pp0,lev,h.q.hc,h.q.he.1]
    ·linarith only[high.eq,h.b0,h.pay.pos,t,h.q.hv.1,y,hg,h.so,h.q.hL,A,h.q.hc,mx,h.q.he.2,h.q.hi,um,pp2,lev]
    ·linarith only[h.q.hv.2,hg,h.q.he.1,h.q.hv.1,A,mx,pp3,h.b0,h.q.hc,h.q.hL,h.so,t,pp1,um,y,high.eq,lev]
    ·linarith only[y,h.q.hv.1,hg,mx,A,h.q.hc,h.q.hL,um,pp3,h.q.he.1,h.q.hv.2,pp1,high.eq,h.b0,t,h.so,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·have mx:=yy46 t
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[h.q.hv.1,h.q.he.2,high.eq,y,h.q.hc,t,h.pay.pos,hg,high.w2,bx0t0,um,lev,h.q.ha,mx,l,pp1]
      ·linarith only[high.eq,bx0t0,mx,h.q.he.1,g,pp1,h.q.hc,l,h.pay.floor,lm,y,s0,t,av,ie,lev]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[g,h.q.he.2,bx0t0,t,h.q.hv.1,h.q.hc,lev,h.q.ha,ut,y,pp0,l,mx,pp3,high.w2,high.eq]
      ·linarith only[h.q.he.1,h.q.hi,bx0t0,high.eq,pp1,g,mx,pp3,pp0,l,y,h.q.hc,t,ut,lev,s0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[hg,high.eq,high.w2,h.q.hv.1,lev,h.q.he.2,h.q.ha,bx0t0,pp1]
      ·linarith only[pp3,g,mx,s0,t,pp0,h.q.hc,ut,high.eq,y,h.q.hi,lev,l,bx0t0,pp1,lm]
     ·linarith only[high.eq,l,lm,mx,y,pp3,A,h.q.hc,s0,um,g,t,h.q.ha,h.q.he.1,h.q.hv.2,lev]
     ·linarith only[mx,y,pp3,h.q.he.1,g,A,l,h.q.hc,h.q.ha,t,high.eq,lm,um,h.q.hv.2,lev,s0]
    ·have s06:1≤e:=by have:=D;omega
     have mx:=yy46 t
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[s04,pp0]
     ·linarith only[s01,high.eq,s06,A,g,y,lev,high.w2,h.q.hc,mx,l,s0,s05,t,pp3,h.q.hi]
     ·linarith only[h.q.hi,pp2,s01,h.q.he.2,high.w2,s0]
     ·linarith only[high.w2,s01,s0,pp1,h.q.hv.2,s06]
     ·linarith only[s01,s0,h.q.hv.2,pp1,high.w2,s06]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     have mx:=yy76 t
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[y7,uv,high.w5,h.q.hL,ie,g,high.eq,h.q.hc,h.q.hi,mx,t,h.q.hv.1,high.w2,lev,pp1,h.pay.floor]
     ·linarith only[high.w2,h.q.hc,t,h.q.hi,high.eq,g,ut,h.q.hL,high.w5,mx,pp3,y7,pp0,h.q.hv.1,lev,h.q.he.1]
     ·linarith only[high.eq,g,t,h.q.hc,mx,pp0,y7,ie,h.q.he.2,pp3,high.w2,ut,h.q.hi,lm,lev,h.q.hL]
     ·linarith only[g,pp1,h.q.hv.1,t,h.q.hL,um,y,high.eq,h.q.he.1,h.q.hc,A,pp3,lm,mx,h.q.hv.2,lev]
     ·linarith only[g,h.q.he.1,h.q.hL,h.q.hv.2,high.eq,mx,h.q.hc,um,A,y,t,pp3,h.q.hv.1,pp1,lm,lev]
    ·have mx:=yy76 t
     linarith only[h.pay.floor,ie,av,lm,A,h.q.hL,high.eq,y,h.q.ha,h.q.he.2,h.q.hi,mx,h.q.hc,ge8,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   have mx:=restY (by have:=h.q.hH;omega)
   simp only[TSpec62,psiSpec] at mx
   linarith only[av,cg,h.b0,h.pay.pos,h.q.he.1,h.q.hL,h.q.hv.1,high.w2,h.q.ha,y,h.so,mx,high.eq,h.q.hi,ut,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   have mx:=restY (by have:=h.q.hH;omega)
   simp only[TSpec62,psiSpec] at mx
   rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
   ·linarith only[cm,high.eq,h.q.hL,h.so,h.q.ha,pp0,y,h.q.he.1,lev,h.pay.pos,h.q.hi,h.q.hv.1,mx,high.w2,g,h.b0,av]
   ·rcases top with bx0t0|⟨bx0t0,bx0t1,bx0t2⟩|bx0t0
    ·linarith only[high.eq,g,lev,bx0t0,cm,h.so,h.pay.pos,h.q.hi,y,um,A,mx,h.q.ha,h.q.hL,h.q.hv.1,h.b0,h.q.he.1]
    ·linarith only[um,h.q.he.1,h.pay.pos,cm,A,h.q.hi,h.q.hv.1,h.q.ha,h.b0,high.eq,y,h.so,high.w2,mx,g,bx0t1,lev]
    ·linarith only[h.q.he.1,h.so,pp3,A,y,mx,h.q.hi,bx0t0,high.eq,um,g,h.q.hL,h.q.hv.1,high.w2,cm,h.b0,lev]
   ·linarith only[h.b0,la,ut,h.q.hL,h.q.hi,y,cm,mx,g,high.w2,A,av,pp1,high.eq,h.pay.pos,lm,lev]
   ·linarith only[h.q.he.1,g,lm,h.q.hL,y,ie,h.b0,mx,high.eq,pp0,pp1,h.so,h.pay.pos,ut,h.q.hv.1,cm,lev]
   ·linarith only[g,cm,h.b0,y,ie,high.eq,h.pay.pos,pp0,h.q.he.1,lm,pp1,ut,h.so,h.q.hL,h.q.hv.1,lev,mx]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have mx:=restY (by have:=h.q.hH;omega)
   simp only[TSpec62,psiSpec] at mx
   linarith only[h.q.hv.1,ut,h.b0,h.q.hL,av,cm,h.q.ha,high.w2,cg,h.pay.pos,high.eq,h.so,mx,h.q.he.1,h.q.hi,y,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
