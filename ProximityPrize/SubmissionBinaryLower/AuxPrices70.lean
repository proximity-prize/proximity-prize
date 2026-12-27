import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LiftJetPrice73
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
theorem soloPrices73High:SoloRules70 16 ⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,re,ut,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pole.1,re,um,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,re,ut,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,re,um,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,re,um,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0]
     ·rcases step53 w (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,ut,z0x0,z0x1,z0x2,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,az,z0x0,z0x1,z0x2,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,az,z0x0,z0x1,z0x2,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,az,z0x0,z0x1,z0x2,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,az,z0x0,z0x1,z0x2,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,az,z0x0,z0x1,z0x2,d0x0,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,z0x0,z0x1,z0x2,d0x0,d1x0,d1x5,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.pay.pole.1,um,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,un,av,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,z0x0,z0x2,d0x0]
   ·rcases step53 r (17) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.cz,ut,hg,z0x1,z0x2,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,ut,z0x2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,z0x1,z0x2,d0x0,d3x0,d3x1,d3x5]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,um,gr,z0x0,z0x2,d2x0,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,um,cm,gr,z0x0,z0x2,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,um,gr,z0x0,z0x2,d2x0,d2x1]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,her,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,ut,her,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,cm,gr,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[solo70,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·rcases step53 e (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·rcases step53 k (1) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hk,wax0,d0x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0,d2x0,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,hk,g0x0,wax1,wax2,wax3,d3x0,d4x0]
        ·have vr:=hv d4x0
         rcases step53 k (4) with d5x0|d5x0
         ·linarith only[h.q.hv.2,h.b0,h.so,hk,d1x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hk,g0x0,wax1,wax2,wax3,d3x0,d4x0,d4x5,d5x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,re,av,hk,xmu,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.limit,h.pay.pole.1,av,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 r (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.bi,h.so,h.cz,re,ut,ie,g0x0,wax0,wax1,wax2,d2x0]
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,hk,g0x0,wax0,wax1,wax2,d2x0,d3x0]
       ·rcases step53 k (0) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hs,hk,d2x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,um,hk,g0x0,wax0,wax1,wax2,d2x0,d5x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,hk,g0x0,wax0,wax1,wax2,d2x0,d4x0,d5x0]
         ·have vr:=hv d5x0
          rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·linarith only[h.q.he.2,vr,d6x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d5x0,d5x5,d6x0]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,un,av,cm,hk,hL,lmu,xmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,ut,lmu,xmu,g0x0,y,d0x0,d1x1,d2x0]
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hi,h.q.hK,h.bi,h.so,h.cz,re,ut,ie,xmu,g0x0,y,d0x0,d1x1,d2x0,d3x0]
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,hk,xmu,g0x0,y,d0x0,d1x1,d2x0,d3x0,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·linarith only[h.q.hs,hk,d3x0,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,ut,hk,xmu,g0x0,y,d0x0,d1x1,d2x0,d3x0,d6x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,ut,hk,xmu,g0x0,y,d1x1,d2x0,d2x1,d3x0,d5x0,d6x0]
         ·have vr:=hv d6x0
          rcases splitGap53 h.q.hp (by decide) (0) with d7x0|d7x0
          ·linarith only[h.q.he.2,vr,d7x0]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,xmu,g0x0,y,d0x0,d1x1,d2x0,d6x0,d6x5,d7x0]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,cm,hk,lmu,xmu,y,d0x0,d1x0,d2x0]
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hi,h.q.hK,h.bi,h.so,h.cz,re,ut,cm,ie,xmu,y,d0x0,d1x0,d2x0,d3x0]
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,cm,hk,xmu,y,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·linarith only[h.q.hs,hk,d3x0,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,ut,cm,hk,xmu,y,d0x0,d1x0,d2x0,d3x0,d6x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,ut,cm,hk,xmu,y,d1x0,d2x0,d2x1,d3x0,d5x0,d6x0]
         ·have vr:=hv d6x0
          rcases splitGap53 h.q.hp (by decide) (0) with d7x0|d7x0
          ·linarith only[h.q.he.2,vr,d7x0]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,cm,hk,xmu,y,d1x0,d2x0,d2x1,d6x0,d6x5,d7x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,ut,cm,hk,rv,lmu,xmu,y,d0x0,d1x1]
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
   simp only[Main,solo70,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.cz,h.pay.pole.1,um,hg,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,ut,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,um,lm,high.eq,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,ut,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,cm,lm,high.eq,g0x0,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,lm,high.eq,g0x0,g0x1,y]
theorem soloPrices73J:SoloRules70 16 ⟨1308672,654336,-619520,228152,283848,-512000,-21704,0,116395,369664,0,131072,-287328,67387,20448,1556,16739⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,re,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,re,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,re,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.so,h.cz,ut,ez,kz,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,un,av,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,cm,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[solo70,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·rcases step53 k (2) with d1x0|d1x0
     ·rcases step53 r (7) with d2x0|d2x0
      ·rcases step53 k (1) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,um,hk,g0x0,wax1,wax2,wax3,d1x0,d2x0]
     ·rcases step53 e (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0,d1x0,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,ut,g0x0,wax1,wax2,wax3,d1x0,d2x0,d3x0,d4x0]
        ·have vr:=hv d4x0
         rcases step53 z (2) with d5x0|d5x0
         ·rcases step53 k (4) with d6x0|d6x0
          ·linarith only[h.q.hv.2,h.b0,h.so,hk,d2x0,d3x0,d4x0,d6x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,hk,g0x0,wax1,wax2,wax3,d2x0,d3x0,d4x0,d4x5,d6x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,hk,g0x0,wax1,wax2,wax3,d2x0,d3x0,d4x0,d4x5,d5x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,re,ut,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,un,av,cm,hk,hL,lmu,xmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.hi,h.q.hv.2,h.q.hr,h.q.hK,h.bi,h.so,h.cz,re,ut,lmu,xmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pole.1,um,cm,lmu,xmu,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.cz,re,ut,cm,hk,rv,xmu,y,d0x0,d1x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.q.hv.2,h.q.hr,h.q.hK,h.bi,h.so,h.cz,h.pay.pole.1,re,um,cm,lmu,xmu,y,d0x0,d1x1]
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
   simp only[Main,solo70,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.cz,h.pay.pole.1,um,hg,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases step53 k (10) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,um,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x1,d2x5]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
     ·rcases step53 p (34) with d2x0|d2x0
      ·rcases step53 k (13) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,d1x0,d3x0]
      ·rcases step53 k (13) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0]
    ·rcases step53 b (0) with d1x0|d1x0
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d3x0,d3x1,d3x5]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,av,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,um,lm,high.eq,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,cm,lm,high.eq,g0x0,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,um,lm,high.eq,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
