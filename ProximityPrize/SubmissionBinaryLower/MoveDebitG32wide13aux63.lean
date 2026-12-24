import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem yz63_aux {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .aux) H t z L xT yW):
  (t=0 → -6*z≤yW) ∧
  (4*t=H → -4*H-2*z≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → -2*H+8*(t)-2*z≤yW):=by
 simp only[Zero,TSpec62,auxSpec] at w
 omega
private theorem yf63_aux {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .aux).low*H+(TSpec62 .aux).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,auxSpec] at w
 omega
private theorem yn63_aux {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .aux) G H a r w i L xT yW):
  (G=H → 15*H-24*(r+i)≤yW) ∧
  (2*H≤G → 8*G-14*(r+i)-4*H≤yW):=by
 obtain ⟨M,choice,_,_,_,rest,one⟩:=f
 simp only[TSpec62,auxSpec] at rest one
 constructor
 ·intro eq
  specialize one eq
  omega
 intro lo
 specialize rest (by omega)
 omega
private theorem ym63_aux {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .aux) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → 0≤yW) ∧
  (4*t=4*H → 3*H≤yW) ∧
  (4*t=5*H → -2*H≤yW) ∧
  (4*t=6*H → -6*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,auxSpec] at w
 omega
theorem debitG32wide13aux:MixRules62 .aux 32 ⟨510226511068,510226511068,-398636065669,149610137873,240250783705,-389860920477,-64176577873,0,20543299326,213786714627,7092894137,52477440043,-162262940068,17815559556,12926365824,8799207771,4402328310⟩ 2969259926:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  obtain ⟨yy0,yy1,yy8,yy10⟩:=yz63_aux h.q.hH h.cz mix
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
   linarith only[h.b0,h.q.hi,h.q.hv.1,l,h.so,re,h.q.hc,mx,h.pay.pos,y,x,t,ezr,erz,ut]
  ·have mx:=yy1 t
   rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[pp1,h.q.ha,t,h.pay.pos,mx,erz,lev,h.q.he.1,y,h.q.hv.1,h.q.hr,h.q.hX,h.q.hL,um,h.q.hc,h.cz,h.q.hi]
   ·linarith only[mx,h.q.hX,h.q.hL,h.q.he.2,h.limit,t,y,rb,re,h.q.hv.2,h.q.hi,pp0,h.cz,um,h.q.hc,lev,pp1]
   ·linarith only[pp0,h.q.hi,h.q.he.1,h.q.hr,mx,ut,h.q.hv.1,h.limit,h.cz,h.q.hc,t,pp3,y,h.q.hL,erz,h.q.hX,lev]
   ·linarith only[h.q.hL,h.limit,h.q.hv.1,h.q.hr,re,h.q.hi,A,h.q.hX,h.cz,erz,t,mx,h.q.hc,pp3,y,ezr,lev]
   ·linarith only[az,h.q.hv.1,h.q.hv.2,pp3,ut,pp0,h.q.ha,h.q.hL,mx,erz,y,h.q.hX,h.cz,h.q.he.1,t,h.q.hc,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[ut,pp0,erz,h.q.hc,t,bx0t0,re,y,h.q.hi,h.q.hX,h.limit,h.q.hL,pp3,h.pay.common63,mx,h.cz,lev]
    ·linarith only[h.q.hX,h.q.hL,pp3,bx0t1,h.q.hc,h.q.he.1,y,mx,h.q.hi,t,h.cz,A,erz,ezr,bx0t0,un,lev]
   ·rcases h.vCases with bx0t0|⟨bx0t0,bx0t1,bx0t2,bx0t3,bx0t4,bx0t5⟩
    ·linarith only[h.q.hL,h.cz,h.limit,h.q.hc,ut,h.q.hi,h.q.hX,y,erz,pp0,re,h.pay.common63,mx,t,bx0t0,pp3,lev]
    ·linarith only[y,h.q.hi,un,ezr,bx0t1,mx,erz,A,h.q.hc,h.q.he.1,h.cz,h.q.hX,h.q.hL,bx0t0,t,lev,pp3]
  ·have mx:=yy8 (by clear * - t lev;omega)
   linarith only[h.q.hv.2,h.q.hv.1,y,h.q.hX,t,h.q.he.2,h.q.hL,h.pay.pos,mx,erz,h.q.hr,rb,h.q.hc,h.cz,um,lev]
  ·have mx:=yy8 (by clear * - t lev;omega)
   linarith only[h.q.hL,t,h.q.hv.2,h.cz,um,h.q.he.2,mx,h.q.hX,h.q.hr,h.q.hv.1,rb,h.q.hc,h.pay.pos,erz,y,lev]
  ·have mx:=yy10 t
   rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·have tv0:=h.pay.pole.2.2.1 (by clear * - pp0;omega)
    rcases splitGap53 h.q.hp (by decide) (3) with bx0t0|bx0t0
    ·linarith only[lev,bx0t0,h.q.hv.1,t,kwz,ez]
    ·linarith only[h.q.hX,pp0,h.q.hc,tv0,y,h.so,uk,mx,bx0t0,kwz,h.q.hL,h.cz,h.q.hi,h.pay.pos,lev,h.q.he.2,h.b0]
   ·rcases splitGap53 h.q.hp (by decide) (3) with bx0t0|bx0t0
    ·linarith only[h.q.hv.1,t,ez,lev,kwz,bx0t0]
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with bx1t0|bx1t0
     ·linarith only[h.q.hL,kwz,h.q.he.2,um,h.b0,h.so,h.q.hv.2,mx,h.q.hc,h.q.hX,h.q.hi,h.cz,lev,y,A,h.pay.pos,bx1t0]
     ·linarith only[h.pay.pos,y,bx0t0,pp0,h.q.hL,h.q.hX,h.so,bx1t0,h.q.hi,h.q.hv.1,ut,ez,h.q.hc,mx,h.cz,h.b0,lev]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hX,pp2,pp1,t,A,h.so,mx,h.cz,h.b0,h.q.ha,h.pay.pos,h.q.hi,y,h.q.hc,um,lev]
   ·linarith only[y,pp1,h.q.hL,mx,h.q.hi,h.so,h.pay.pos,um,h.q.ha,A,pp2,t,h.q.he.2,h.cz,h.q.hX,h.b0,h.q.hc,lev]
   ·linarith only[t,A,h.pay.pos,mx,h.q.hX,pp2,h.cz,y,h.q.ha,h.q.hi,h.so,h.q.hc,h.q.hL,h.q.he.2,pp1,um,h.b0,lev]
   ·linarith only[h.q.hc,h.q.hX,pp1,um,h.q.hL,mx,A,h.so,h.q.ha,h.q.he.2,h.b0,h.q.hi,pp2,h.cz,pp3,y,t,lev]
   ·linarith only[h.q.hc,h.q.hX,t,h.q.hL,h.b0,h.so,pp3,h.q.he.2,mx,y,pp2,pp1,um,h.q.hv.1,h.cz,A,h.q.hi,lev]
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
  obtain ⟨yy11,yy13⟩:=yf63_aux h.q.hH mix
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,hi,y⟩|⟨t,hi,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·have mx:=yy11 t
    linarith only[h.b0,s0,h.q.hv.2,h.pay.pos,hg,y,um,h.q.hc,h.q.hi,h.q.hL,h.q.hK,h.q.hX,h.so,h.cz,mx,A,h.q.he.2,lev]
   ·have mx:=yy11 t
    linarith only[A,h.q.he.2,h.q.ha,h.pay.pos,s0,hg,h.so,h.q.hi,h.b0,h.q.hv.1,y,um,mx,h.q.hc,h.cz,t,h.q.hL,h.q.hX,lev]
  ·rcases hf with s0|s0
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[h.q.hi,s0,hg,h.q.hc,h.q.hv.2,h.q.hL,mx,um,h.so,h.q.he.2,t,h.pay.pos,y,h.q.hX,A,h.b0,h.cz,lev]
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[s0,h.q.he.2,y,h.so,h.q.hi,h.q.hX,h.q.hc,hg,h.cz,ut,h.b0,um,h.q.hL,h.q.hv.1,h.pay.pos,h.q.ha,mx,t,lev]
  ·rcases hf with s0|s0
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[h.pay.pos,h.q.hv.2,A,h.b0,h.cz,h.q.he.2,um,h.so,y,h.q.hL,s0,hg,h.q.hi,h.q.hX,t,h.q.hc,mx,lev]
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[y,mx,A,h.pay.pos,t,s0,av,h.q.he.2,h.q.hX,un,h.so,cm,h.cz,h.q.hi,her,h.q.hL,h.b0,ef,lev]
  ·rcases hf with s0|s0
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[h.q.hL,y,h.q.he.2,hw,h.q.hi,h.q.ha,hg,t,um,s0,h.cz,h.q.hc,h.q.hv.2,h.pay.floor,mx,A,lev,h.q.hX]
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[h.q.ha,gr,A,h.cz,h.pay.floor,h.b0,um,hw,h.q.hc,h.so,h.q.hv.2,y,h.q.hX,h.q.he.2,t,h.q.hi,mx,h.q.hL,lev]
  ·rcases hf with s0|s0
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[A,h.q.hv.2,um,h.pay.floor,h.q.he.2,hg,mx,h.q.hX,h.cz,h.q.ha,h.q.hL,hw,s0,h.q.hc,t,h.q.hi,y,lev]
   ·have mx:=yy13 (by clear * - t lev;omega)
    linarith only[t,h.q.he.2,um,h.q.ha,h.q.hi,h.q.hL,h.b0,h.q.hX,h.pay.floor,y,h.q.hc,A,mx,h.cz,gr,h.so,h.q.hv.2,hw,lev]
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
  obtain ⟨yy21,yy28⟩:=yn63_aux h.q.hH h.q.ha h.q.hr h.q.hi h.q.hv.1 hs mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·have mx:=yy21 g
     linarith only[A,h.q.he.2,h.q.hc,h.pay.pos,mx,hg,um,t,h.q.hv.1,xmu,s0,lmu,hk,h.b0,h.q.ha,y,h.cz,h.q.hi,h.so,lev]
    ·have mx:=yy21 g
     linarith only[t,h.so,h.q.hv.2,s0,h.q.hc,hk,A,mx,xmu,h.q.hi,h.b0,h.pay.pos,lmu,hg,h.q.he.2,y,um,h.cz,lev]
   ·rcases nu with s0|s0
    ·have mx:=yy21 g
     linarith only[t,h.b0,y,h.q.ha,hk,s0,h.q.hi,h.q.hv.1,hg,h.q.hc,um,A,xmu,mx,h.q.he.2,h.pay.pos,l,h.so,h.cz,lev]
    ·have mx:=yy21 g
     linarith only[xmu,h.q.hi,hg,y,l,mx,hk,um,h.b0,h.q.hc,h.so,t,h.q.he.2,s0,h.q.hv.2,h.pay.pos,h.cz,A,lev]
   ·rcases nu with s0|s0
    ·have mx:=yy21 g
     linarith only[h.q.hi,y,lmu,h.q.hv.1,hg,h.q.hc,h.q.he.2,um,s0,h.so,h.b0,h.q.ha,h.cz,mx,A,h.pay.pos,xmu,hk,t,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·have mx:=yy21 g
      linarith only[h.q.hi,s0,hg,t,y,um,hk,h.q.hc,h.so,h.pay.pos,s1,xmu,lmu,mx,h.b0,h.cz,h.q.he.2,A,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      have mx:=yy21 g
      linarith only[lmu,h.so,s0,mx,hk,s15,h.pay.pos,hg,h.q.hc,xmu,A,h.q.hi,t,h.b0,s1,h.q.he.2,h.cz,y,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·have mx:=yy21 g
     linarith only[hk,y,h.cz,mx,ue,h.b0,x,h.q.hc,l,re,g,uk,h.so,h.q.hi,ut,h.pay.pos,s0,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     have mx:=yy21 g
     linarith only[h.q.hi,x,A,mx,h.so,s05,s07,h.q.hc,g,h.cz,h.pay.pos,h.q.he.2,s0,l,y,hk,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·have mx:=yy28 g
    linarith only[h.pay.pos,h.cz,lmu,mx,g,xmu,hk,h.q.hv.1,hL,h.q.hi,h.q.ha,y,h.q.he.2,h.b0,ut,s0,av,h.so,cm,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·have mx:=yy28 g
     linarith only[cm,h.q.he.2,s1,xmu,um,s0,h.pay.pos,h.b0,g,y,h.cz,lmu,h.so,hk,mx,h.q.hv.2,h.q.hi,A,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·have mx:=yy28 g
      linarith only[hk,ut,s21,xmu,h.pay.pos,rv,ue,g,h.cz,s1,h.q.hi,h.b0,h.so,mx,y,s11,re,h.q.he.2,lev]
     ·have mx:=yy28 g
      linarith only[ue,y,h.q.hv.2,hk,mx,s1,h.q.hi,h.pay.pos,rv,A,cm,s11,s2,h.so,h.q.he.2,h.b0,xmu,h.cz,lev]
     ·have mx:=yy28 g
      linarith only[A,s21,h.q.hi,s2,xmu,h.so,h.q.he.2,s1,h.q.hK,re,y,h.b0,mx,h.q.hv.2,h.cz,h.pay.pos,um,s0,lev]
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
   obtain ⟨yy30,yy33,yy35,yy36,yy46,yy76⟩:=ym63_aux h.q.hH (mainY g)
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hv.1,h.b0,h.q.ha,h.q.hv.2,h.so,high.eq,hg,t,hw,lev]
   ·linarith only[hw,h.q.hv.1,h.so,h.q.hv.2,high.eq,t,h.q.ha,h.b0,hg,lev]
   ·have mx:=yy30 (by clear * - t lev;omega)
    linarith only[h.q.hv.1,um,h.q.ha,l,y,h.b0,A,hg,h.pay.pos,high.eq,h.cz,h.q.he.2,h.q.hX,mx,h.q.hc,hw,t,h.so,lev]
   ·have mx:=yy33 t
    linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.ha,y,h.q.he.2,t,um,h.q.hL,ut,mx,h.q.hv.1,h.so,h.q.hi,hg,h.cz,high.eq,h.b0,lev]
   ·have mx:=yy35 t
    linarith only[hg,h.q.hc,h.q.he.2,A,t,h.q.ha,y,h.q.hi,high.eq,h.cz,h.b0,l,h.q.hv.1,um,mx,h.q.hX,h.pay.pos,h.so,lev]
   ·have mx:=yy36 t
    rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.q.hi,pp0,h.q.he.2,y,h.b0,h.q.hv.1,lev,la,t,h.cz,mx,h.so,hg,h.q.hc,h.q.hL,h.pay.pos,high.eq,x,av]
    ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
     ·linarith only[h.q.hv.2,lev,h.so,bx0t0,t,h.q.hv.1,h.b0,hg,h.q.ha,h.q.he.2,high.eq]
     ·linarith only[h.b0,hg,pp0,la,high.eq,y,h.q.hc,h.q.hi,ut,h.q.hL,t,x,h.so,bx0t0,h.pay.pos,mx,h.cz,h.q.hv.1,lev]
    ·linarith only[h.q.hc,A,h.cz,h.b0,high.eq,h.pay.pos,h.q.hv.1,um,hg,h.q.he.2,x,pp2,h.q.hi,y,h.so,t,mx,h.q.hL,lev]
    ·linarith only[h.q.he.1,h.b0,high.eq,h.q.hv.2,y,h.so,h.q.hc,pp1,x,h.cz,pp3,um,hg,mx,h.q.hL,t,A,h.q.hv.1,lev]
    ·linarith only[h.q.hc,pp3,h.q.hv.2,t,h.b0,pp1,h.q.hv.1,um,y,high.eq,hg,h.cz,h.q.he.1,h.q.hL,h.so,A,lev,mx,x]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·have mx:=yy46 t
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[l,t,av,h.cz,h.q.ha,y,s0,mx,h.q.hi,h.q.hc,g,h.pay.pos,lm,h.q.hX,h.q.he.2,pp1,high.eq,lev]
     ·linarith only[h.q.hc,y,t,mx,pp3,lm,l,s0,ut,h.q.hX,h.q.hv.2,pp0,g,h.q.ha,h.cz,high.eq,h.q.he.2,lev]
     ·rcases splitGap53 h.q.hp (by decide) (10) with bx0t0|bx0t0
      ·linarith only[bx0t0,lev,h.q.ha,high.w2,high.eq,h.q.he.2,pp1,h.q.hv.1,hg]
      ·linarith only[g,mx,pp0,h.q.hX,h.q.he.2,s0,pp3,bx0t0,ut,y,high.w5,high.eq,h.q.hc,h.cz,t,h.q.hi,l,lev]
     ·linarith only[h.q.hv.2,um,y,h.q.hX,high.eq,lm,pp3,s0,l,t,h.q.hc,h.q.he.1,A,h.cz,g,h.q.ha,mx,lev]
     ·linarith only[l,h.q.ha,high.eq,pp3,h.q.hX,A,h.q.hv.2,um,h.cz,s0,t,h.q.he.1,y,lm,g,mx,lev,h.q.hc]
    ·have s06:1≤e:=by have:=D;omega
     have mx:=yy46 t
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[s05,l,h.cz,h.q.he.2,high.w2,h.q.hi,h.q.hc,s01,t,high.eq,s0,g,y,pp3,mx,h.q.hX,A,lev]
     ·linarith only[s01,h.q.he.2,pp2,high.w2,h.q.hi,s0]
     ·linarith only[s0,s01,h.q.hv.2,s06,high.w2,pp1]
     ·linarith only[s06,high.w2,s0,pp1,h.q.hv.2,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     have mx:=yy76 t
     linarith only[ut,t,h.q.hL,high.w2,h.cz,h.q.hc,g,av,h.q.hv.2,high.w5,mx,h.q.he.2,y7,lev,h.pay.floor,h.q.hv.1,high.eq,h.q.hX]
    ·have mx:=yy76 t
     linarith only[h.q.hc,h.q.hL,high.w2,high.eq,high.w5,h.cz,y,ge8,h.q.hv.2,ut,mx,g,h.q.hX,um,h.q.he.2,lev,h.q.hv.1,h.pay.floor]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   have mx:=restY (by have:=h.q.hH;omega)
   simp only[TSpec62,auxSpec] at mx
   linarith only[high.w2,g,h.q.hL,h.b0,h.q.hX,h.pay.pos,h.q.ha,mx,ut,h.q.hv.1,h.q.he.2,um,cg,y,h.cz,high.eq,h.q.hi,h.so,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   have mx:=restY (by have:=h.q.hH;omega)
   simp only[TSpec62,auxSpec] at mx
   linarith only[high.w2,h.q.hi,cm,high.eq,h.q.hX,um,A,h.pay.pos,h.q.he.2,h.b0,h.so,h.q.ha,mx,g,y,h.cz,h.q.hv.1,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have mx:=restY (by have:=h.q.hH;omega)
   simp only[TSpec62,auxSpec] at mx
   linarith only[h.q.hL,h.q.he.2,y,h.pay.pos,h.q.hi,h.q.hv.1,um,h.q.ha,h.q.hX,cg,high.eq,A,h.b0,high.w2,h.so,g,mx,h.cz,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
