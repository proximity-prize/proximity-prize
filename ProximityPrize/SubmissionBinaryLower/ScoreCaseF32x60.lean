import ProximityPrize.SubmissionBinaryLower.Fits65
import ProximityPrize.SubmissionBinaryLower.StableGuard63
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.PriceSiteF32y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem fixedRangeF3263:Rules53 .f 32 ⟨34994209,2494712,-30129790,7061880,8003615,-4468021,-3063129,2157014,2112428,50,0,5000000000,-5403698,474886,470780,0,117354⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,yn,ezr,t0,l0,y0,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,un,yn,ezr,t0,l0,y0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,yn,erz,t0,l0,y0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,t0,l0,y0,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,yn,ezr,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,yn,ezr,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,yn,ezr,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,yn,ezr,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,yn,ezr,t0,l0,y0,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,tf,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,ez,y0,d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,y0,d0x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,tf,y0,d1x0,d3x0,d3x3,d3x5,ve]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,yn,ez,tf,y0,d1x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,hg,hk,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·rcases step53 w (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,yn,hk,g0x0,wax1,wax3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,yn,ie,hk,g0x0,wax1,wax3,d1x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hr,h.bi,h.so,h.cz,re,un,ut,yn,hk,g0x0,wax0,wax2,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,hk,g0x0,wax0,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,yn,ie,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,re,un,ut,av,yn,cm,hk,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,yn,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,yn,hk,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (1) with d4x0|d4x0
       ·rcases step53 k (-1) with d5x0|d5x0
        ·linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d4x0,d5x0]
        ·linarith only[h.q.hr,h.bi,h.so,h.cz,re,un,ut,yn,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,hk,y,d1x0,d1x1,d2x0,d2x1,d4x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,yn,ie,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,yn,cm,hk,rv,lmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,yn,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,yn,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,un,ut,yn,hg,ie,la,high.eq,wax0,wax2,d2x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ay,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,ya,hg,high.eq,wax0,wax2,d0x0,d3x0]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ay,ie,high.eq,g0x0,wax0,wax2,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,yn,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,yn,ay,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,yn,ay,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,yn,ay,lm,la,high.eq,high.w2,g0x0,g0x1,y]
theorem siteF32x0x60:Rules53 .f 32 ⟨230576040,109817879,-415363707,88538680,119143223,-78048279,-41094924,0,30531289,10940481,0,5000000000,-75884556,4644884,6249774,0,1696183⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.bi,h.q.hr,h.q.he.1,h.so,A,un,h.q.hc,h.cz,ezr,erz,kz,l,y]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.bi,h.q.hv.2,h.so,A,ut,uv,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
   ·linarith only[lev,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B]
   ·linarith only[lev,h.q.hi,I,J,A,un,uv,yn,cm,K,D,gr,her,a1,l,y,B]
   ·linarith only[lev,h.q.hi,I,F,J,A,uv,yn,cm,K,D,ie,gr,her,a1,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hi
  have N:=h.q.hc
  have Q:=h.vCases
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,R,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,R,B,re,I,A,uv,N,J,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,R,B,re,I,A,uv,N,J,hg,hs,rv,lmu,t,y,s0]
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,F,D,B,I,A,ut,uv,N,J,hg,hk,lmu,t,y,s0,s1]
     ·have s16:1≤e:=by have:=K;omega
      have s17:=hv s1
      rcases splitGap53 h.q.hp (by decide) (7) with s2|s2
      ·linarith only[lev,F,D,B,I,A,ut,uv,N,J,hg,hk,lmu,t,y,s0,s2]
      ·linarith only[lev,K,F,D,I,A,uv,cm,J,ie,hk,rv,lmu,t,y,s0,s2]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,D,re,I,A,ut,ue,cm,J,hk,rv,l,y,g,s0]
    ·have s06:1≤e:=by have:=K;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,K,F,B,I,A,ut,cm,J,hk,rv,l,y,g,s07,s1]
     ·linarith only[lev,K,F,D,B,I,A,uv,cm,J,hk,rv,l,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,D,R,B,I,A,uv,ue,N,J,hs,rv,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,K,F,D,B,I,A,uv,cm,J,hk,rv,lmu,g,y,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,g,y,s1,s11,s2]
     ·linarith only[lev,F,D,B,I,A,uv,ue,J,hk,rv,hL,g,y,s1,s11,s21]
     ·rcases Q with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·linarith only[lev,F,D,re,I,A,ut,ue,J,hk,rv,y,s1,s11,s2,s21,s3]
      ·have s36:1≤e:=by have:=K;omega
       have s37:=hv s3
       rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
       ·linarith only[lev,K,F,B,I,A,ut,J,hk,rv,y,s1,s11,s2,s21,s37,s4]
       ·linarith only[lev,K,F,D,B,I,A,uv,J,hk,rv,y,s1,s11,s2,s21,s4]
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,hL,y,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.bi
  have M:=h.so
  have N:=h.q.hi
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
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,K,B,D,re,M,A,uv,F,J,hg,high.eq,high.w2,lm,la,y,l]
   ·linarith only[lev,N,h.b0,B,h.q.ha,D,A,uv,F,J,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,K,B,D,re,M,A,uv,F,J,hg,high.eq,high.w2,lm,la,y,l]
   ·rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·linarith only[lev,h.b0,B,D,A,ut,av,F,J,I,hg,high.eq,la,y,t,s1,s2]
      ·linarith only[lev,K,M,A,ut,F,J,I,hg,ie,high.eq,high.w2,la,y,t,s1,s2]
     ·have s16:1≤e:=by have:=N;omega
      linarith only[lev,h.b0,B,D,A,uv,F,J,I,hg,high.eq,la,y,t,s0,s11,s13]
    ·linarith only[lev,N,K,B,M,A,uv,cm,J,I,ie,high.eq,la,g,y,t,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=N;omega
     linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,B,D,M,A,uv,cm,J,I,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,K,B,D,M,A,uv,cm,J,I,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,g,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,cg,y]
theorem siteF32x1x60:Rules53 .f 32 ⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.bi,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,ezr,erz,kz,l,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,B]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.q.he.2,A,ue,h.q.hc,h.cz,h.q.hL,ez,erz,kz,low,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.hv.2
  have K:=h.bi
  have M:=h.cz
  have N:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,F,K,D,A,un,uv,ya,cm,M,I,ef,gr,her,t,y,x,B]
   ·linarith only[lev,F,K,D,h.so,A,un,uv,cm,M,I,gr,her,t,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[lev,F,K,J,D,h.so,A,uv,N,M,I,ef,her,a1,y,B,s0]
    ·linarith only[lev,F,K,J,h.q.ha,A,uv,ue,ya,cm,M,I,ef,her,a1,y,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,F,K,J,D,A,uv,N,M,hg,ef,her,a1,l,y,B,s0]
    ·linarith only[lev,F,K,J,h.q.ha,A,uv,ya,cm,M,I,ef,her,a1,l,y,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,F,K,D,A,un,uv,N,M,I,hg,hw,ef,her,y,B,s0]
    ·linarith only[lev,F,K,D,A,un,uv,ya,N,cm,M,I,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.hv.2
  have R:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,B,s0]
    ·linarith only[lev,I,Q,D,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,B,s0]
    ·linarith only[lev,I,Q,D,J,A,un,uv,N,K,hg,hs,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,l,y,B,s0]
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 w (10) with s2|s2
      ·linarith only[lev,I,Q,D,J,A,ut,N,K,hg,hk,lmu,t,y,B,s0,s1,s2]
      ·rcases splitGap53 h.q.hp (by decide) (7) with s3|s3
       ·linarith only[lev,I,h.q.hv.1,Q,D,J,A,ut,ya,cm,K,hk,l,y,g,h.limit,s2,s3]
       ·rcases step53 w (11) with s4|s4
        ·linarith only[lev,F,I,D,J,A,ut,cm,K,hs,l,y,g,B,s1,s3,s4]
        ·linarith only[lev,I,D,J,A,ut,cm,K,hs,lmu,l,y,g,B,s0,s1,s3,s4]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lev,F,I,D,J,A,uv,ya,N,K,hg,hs,rv,lmu,t,y,B,s0,s11]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,I,D,re,J,A,un,ue,cm,K,hs,l,y,g,B,s0,s1]
     ·rcases step53 i 0 with s2|s2
      ·linarith only[lev,I,D,re,J,A,ut,cm,K,hk,l,y,g,B,s0,s1,s2]
      ·linarith only[lev,I,D,re,J,A,ut,cm,K,hk,hs,l,y,g,B,s0,s2]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,D,re,J,A,ue,ya,N,K,hs,rv,hL,lmu,g,y,B,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,I,Q,D,J,A,uv,cm,K,hs,rv,lmu,g,y,B,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,I,D,J,A,uv,cm,K,hs,rv,g,y,B,s0,s1,s11,s2]
     ·linarith only[lev,F,I,D,J,A,uv,K,hs,rv,hL,g,y,B,s0,s1,s11,s21]
     ·rcases R with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·rcases step53 w (0) with s4|s4
       ·linarith only[lev,I,D,re,J,A,un,ue,K,hs,y,B,s1,s11,s2,s21,s3,s4]
       ·rcases step53 i 0 with s5|s5
        ·linarith only[lev,I,D,re,J,A,ut,K,hk,y,B,s1,s11,s2,s21,s3,s4,s5]
        ·linarith only[lev,I,D,re,J,A,ut,K,hk,hs,y,B,s1,s11,s2,s21,s3,s5]
      ·have s36:1≤e:=by have:=F;omega
       have s37:=hv s3
       linarith only[lev,F,I,D,J,A,ue,ya,K,hs,rv,y,B,s1,s11,s2,s21,s31,s37]
     ·linarith only[lev,F,I,D,J,A,uv,cm,K,hs,rv,hL,y,B,s0,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hc
  have K:=h.oddLimit
  have M:=h.bi
  have N:=h.so
  have Q:=h.q.hv.1
  have R:=h.q.hv.2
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
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,M,B,N,A,uv,J,I,hg,high.eq,hw,high.w2,lm,la,y,t,l,K]
   ·linarith only[lev,M,B,N,A,uv,ya,J,I,F,hg,high.eq,hw,high.w2,la,y,t,K]
   ·linarith only[lev,D,M,B,N,A,uv,ya,J,I,hg,high.w2,lm,la,y,t,l,K]
   ·linarith only[lev,D,M,B,N,A,uv,ya,J,I,F,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,M,B,N,A,uv,ya,J,I,hg,high.w2,high.w5,lm,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·linarith only[lev,D,h.b0,Q,B,N,A,ut,ya,J,I,F,hg,high.eq,la,y,t,s2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only[lev,D,h.b0,Q,N,A,ut,ya,J,I,F,hg,high.eq,la,y,t,s2,s3]
       ·linarith only[lev,D,M,Q,B,N,A,ut,ya,J,I,F,hg,high.eq,y,t,s2,s3]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,h.b0,B,A,ut,ya,J,I,F,hg,high.eq,la,y,t,s0,s11,s13]
    ·linarith only[lev,D,M,B,N,A,uv,ya,J,I,F,hg,high.eq,high.w2,lm,y,t,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
     ·linarith only[lev,M,h.q.ha,B,A,av,ya,J,I,hg,high.eq,high.w2,high.w5,lm,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·linarith only[lev,D,M,A,ut,ya,cm,I,high.eq,high.w5,lm,g,y,t,l,s0,s1,s2]
      ·linarith only[lev,D,M,B,A,ut,ya,cm,I,high.w2,high.w5,lm,g,y,t,l,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,M,B,A,ut,ya,cm,I,high.w2,high.w5,lm,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,M,R,B,N,A,uv,ya,cm,I,F,high.eq,high.w2,high.w5,g,y7,eq7]
    ·linarith only[lev,D,M,B,N,A,un,uv,ya,cm,I,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,D,M,R,B,N,A,uv,ya,I,F,high.w2,high.w5,lm,g,cg,y,K]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,D,M,R,B,N,A,uv,ya,I,F,high.w2,high.w5,lm,g,cg,y,K]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,M,B,N,A,un,uv,ya,cm,I,F,high.w2,high.w5,lm,cg,y,K]
theorem siteF32x2x60:Rules53 .f 32 ⟨176214533,131437626,-293585380,67782817,88957782,-156739959,-30481401,0,19799724,0,0,5000002400,-55536867,320,4587282,1092659,1130337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,B,J,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,B,J,A,un,ue,yn,D,K,F,I,ezr,erz,kwz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0|s0
   ·linarith only[lev,B,J,h.q.he.2,A,ut,D,K,F,I,ez,kz,kwz,low,y,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s2|s2
     ·linarith only[lev,B,J,h.q.he.2,h.so,A,uv,D,K,F,I,ez,ezr,kwz,y,s2]
     ·linarith only[lev,B,J,h.so,A,ut,D,K,F,I,ez,kz,y,s0,s1,s2]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,B,J,A,uv,D,K,F,I,ez,ezr,kz,kwz,y,s0,s16]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,D,J,h.q.ha,B,K,A,un,uv,ue,h.q.hc,M,F,I,hg,her,y,x]
   ·linarith only[lev,D,J,B,K,A,un,uv,ue,h.q.hc,cm,M,F,I,her,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,D,J,B,K,A,un,uv,ue,cm,M,F,I,gr,her,t,y]
   ·linarith only[lev,D,J,B,re,K,A,un,uv,cm,M,F,I,gr,her,a1,y]
   ·linarith only[lev,D,J,h.q.hv.2,B,K,A,uv,ue,cm,M,F,I,gr,her,a1,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hv.2
  have N:=h.q.hc
  have Q:=h.q.hp
  have R:=h.vCases
  have S:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,K,S,B,I,A,uv,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,D,F,B,I,A,un,uv,N,J,hg,hk,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,S,B,I,A,uv,ue,N,J,hg,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,D,F,K,B,I,A,uv,N,J,hg,hk,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,S,B,I,A,uv,ue,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,F,K,B,I,A,ut,uv,N,J,hg,hk,lmu,xmu,t,y,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      have s17:=hv s1
      rcases splitGap53 Q (by decide) (7) with s2|s2
      ·linarith only[lev,F,K,B,I,A,ut,uv,N,J,hg,hk,lmu,xmu,t,y,s0,s2]
      ·linarith only[lev,D,F,B,I,A,un,uv,cm,J,hk,lmu,l,x,y,g,s0,s2]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,F,B,re,I,A,un,ue,cm,J,hk,l,x,y,g,s0,s1]
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 Q (by decide) (0) with s3|s3
       ·linarith only[lev,F,h.q.hv.1,B,I,A,ut,cm,J,hs,l,x,y,g,s1,s2,s3]
       ·linarith only[lev,D,F,B,I,A,ue,cm,J,hk,l,x,y,g,s0,s1,s3]
      ·linarith only[lev,F,B,re,I,A,ut,cm,J,hk,l,x,y,g,s0,s1,s2]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 Q (by decide) (0) with s1|s1
     ·linarith only[lev,D,F,B,I,A,ut,cm,J,hk,rv,l,x,y,g,s07,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·linarith only[lev,D,F,K,B,I,A,uv,cm,J,hk,l,x,y,g,s1,s3]
       ·linarith only[lev,F,K,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s1,s3]
      ·linarith only[lev,D,F,K,B,I,A,uv,ya,cm,J,hk,l,x,y,g,s01,s1,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,F,S,B,I,A,uv,ue,N,J,hs,rv,hL,hX,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,K,B,I,A,un,uv,cm,J,hk,rv,lmu,xmu,g,y,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,D,F,B,I,A,uv,ue,cm,J,hk,rv,xmu,g,y,s0,s1,s2]
     ·linarith only[lev,D,F,B,I,A,uv,ue,J,hk,rv,hX,xmu,g,y,s0,s1,s21]
     ·rcases R with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·rcases step53 w (0) with s4|s4
       ·linarith only[lev,F,B,re,I,A,un,ue,J,hk,xmu,y,s1,s11,s2,s21,s3,s4]
       ·rcases step53 i 0 with s5|s5
        ·rcases splitGap53 Q (by decide) (0) with s6|s6
         ·linarith only[lev,F,h.q.hv.1,B,I,A,ut,J,hs,xmu,y,s1,s11,s2,s21,s4,s5,s6]
         ·linarith only[lev,D,F,B,I,A,ue,J,hk,xmu,y,s1,s11,s2,s21,s3,s4,s6]
        ·linarith only[lev,F,B,re,I,A,ut,J,hk,xmu,y,s1,s11,s2,s21,s3,s4,s5]
      ·have s36:1≤e:=by have:=D;omega
       have s37:=hv s3
       rcases splitGap53 Q (by decide) (0) with s4|s4
       ·linarith only[lev,D,F,B,I,A,uv,J,hk,rv,xmu,y,s1,s11,s2,s21,s37,s4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
        ·rcases step53 w (0) with s6|s6
         ·linarith only[lev,D,F,K,B,I,A,uv,J,hk,xmu,y,s1,s11,s2,s21,s4,s6]
         ·linarith only[lev,F,K,B,I,A,ut,J,hs,xmu,y,s1,s11,s2,s21,s33,s4,s6]
        ·linarith only[lev,D,F,K,B,I,A,uv,ya,J,hk,xmu,y,s1,s11,s2,s21,s31,s4,s5]
     ·linarith only[lev,D,F,B,I,A,uv,ue,cm,J,hk,rv,hX,xmu,y,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.q.hc
  have M:=h.b0
  have N:=h.so
  have Q:=h.q.hv.2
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
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,D,M,B,N,A,uv,ue,K,I,hg,high.eq,high.w2,la,y,t,l,x]
   ·linarith only[lev,D,M,B,N,A,uv,K,I,F,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,D,M,B,N,A,uv,ue,K,I,J,hg,high.eq,high.w2,lm,la,y,l]
   ·linarith only[lev,D,M,Q,h.q.ha,B,A,uv,K,I,F,J,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,D,M,B,N,A,uv,K,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·linarith only[lev,M,Q,h.q.ha,B,N,A,ut,K,I,F,hg,high.eq,la,y,t,x,s2]
      ·linarith only[lev,D,M,B,N,A,ut,K,I,F,high.eq,lm,la,y,t,x,s1,s2]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,M,Q,B,A,uv,K,I,F,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·linarith only[lev,D,M,Q,B,N,A,uv,cm,I,F,high.eq,la,g,y,t,x,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,h.bi,h.q.ha,B,A,av,cm,I,J,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,h.bi,B,A,ut,cm,I,J,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,h.bi,B,A,ut,uv,cm,I,F,J,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,h.bi,B,A,ut,uv,cm,I,F,J,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,D,M,B,N,A,uv,ue,I,F,J,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,D,M,B,N,A,uv,ue,I,F,J,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,M,B,N,A,uv,ue,cm,I,F,J,high.eq,hw,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 44000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseF32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨230576040,109817879,-415363707,88538680,119143223,-78048279,-41094924,0,30531289,10940481,0,5000000000,-75884556,4644884,6249774,0,1696183⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF32x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1058394806,690672626,-864746004,139702363,580286906,-243166492,-264625114,-143172484,32878831,0,0,5000000000,-128742713,52025431,18486171,0,1826602⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨176214533,131437626,-293585380,67782817,88957782,-156739959,-30481401,0,19799724,0,0,5000002400,-55536867,320,4587282,1092659,1130337⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  have high63:=prices ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p2⟩
  norm_num[Line53.total,Line53.offset] at high63
  have width63:=prices ⟨34994209,2494712,-30129790,7061880,8003615,-4468021,-3063129,2157014,2112428,50,0,5000000000,-5403698,474886,470780,0,117354⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact fixedRangeF3263⟩
  norm_num[Line53.total,Line53.offset] at width63
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,band.cap,band.cc,band.xx,p2,high63,width63,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n0,b.n1,b.p12,b.p13,b.p16,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p0,p1]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,band.cap,band.cc,band.xx,p2,high63,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p0,p1]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,p1,p2,band.cc,band.xx,fee,b.p8,mn,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,p0]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le,p1]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,p2,band.cc,band.xx,fee,b.p8,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n3,b.p12,b.p13,b.p14,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,p1,p2,band.cc,band.xx,fee,mn,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.p12,b.p13,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,p0]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n1,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le]
    · linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,band.xx,p0,p2,width63,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.n3,b.p12,b.p13,b.p14,b.p16,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,cut,p1]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.r0,b.r3,mn,band.cap,p0,p1,p2,band.cc,band.xx,fee,b.p8,b.p17,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.p10,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,band.zn,ri,le]
    · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,p0,p2,band.cc,band.xx,fee,b.p8,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p10,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,band.zn,ri,le,p1]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,band.cap,p0,p2,band.cc,band.xx,fee,mn,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le,p1]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cap,band.cc,high63,width63,band.zn,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n0,b.n1,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.xx,ri,le,p0,p1,p2]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,mn,band.cap,band.cc,high63,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.xx,band.zn,ri,le,p0,p1,p2]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,p1,p2,band.cc,band.xx,fee,b.p8,mn,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,p0]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le,p1]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,p2,band.cc,band.xx,fee,b.p8,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n3,b.p12,b.p13,b.p14,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le]
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,p1,p2,band.cc,band.xx,fee,mn,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.p12,b.p13,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,p0]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n1,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le]
  · linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p0,p2,width63,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p1]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.r0,b.r3,mn,band.cap,p0,p1,p2,band.cc,band.xx,fee,b.p8,b.p17,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.p10,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,band.zn,ri,le]
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,p0,p2,band.cc,band.xx,fee,b.p8,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p10,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,band.zn,ri,le,p1]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,band.cap,p0,p2,band.cc,band.xx,fee,mn,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le,p1]
