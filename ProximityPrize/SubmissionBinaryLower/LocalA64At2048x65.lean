import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option Elab.async false

set_option linter.all false

section UnitLocalA64At1024x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At1024x65_0:Rules53 .a 1024 ⟨18639843,17484404,-16421113,4946886,8621966,-13568252,0,0,4505203,50,246860,3638874,-8037976,2213976,464825,214595,368996⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,ez,ezr,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d0x0,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d0x0,d0x2,d0x3]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d1x0]
    ·linarith only[d0x0,d1x0]
    ·rcases step53 k (289) with d2x0|d2x0
     ·rcases step53 p (4059) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d2x0,d3x0]
      ·rcases step53 k (288) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,rb,ez,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,rb,ez,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (127) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (256) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x1,z0x2,d0x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d5x0,d6x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,z0x0,z0x1,z0x2,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d3x2,d4x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,z0x0,z0x1,z0x2,d1x1,d2x0,d2x5,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,uk,hs,g0x0,wax0,wax1,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,ie,hk,hs,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,uk,hs,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,xmu,y,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (853) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (853) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At1024x65

section UnitLocalA64At128x65
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def price0fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1856333212 (.sub (.v 0) (.v 1))) (.mul 1750982119 (.v 1))) (.mul (-1644500558) (.v 2))) (.mul 507145820 (.v 3))) (.mul 851673963 (.sub (.v 4) (.v 5)))) (.mul (-1358812763) (.v 6))) (.mul 479419312 (.v 7))) (.mul 24721644 (.v 8))) (.mul 351891787 (.v 9))) (.mul 233610604 (.v 10))) (.mul 42686987 (.v 11))) (.mul 14497267 (.v 12))) (.mul 38933434 (.v 13))) (.k 0)
private noncomputable def price0fr1:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def price0fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def price0fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def price0fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def price0fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def price0fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def price0fr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def price0fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def price0fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price0fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def price0fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def price0fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def price0fr13:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def price0fr14:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def price0fr15:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def price0fr16:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def price0fr17:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def price0fr18:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def price0fr19:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def price0fr20:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def price0fr21:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def price0fr22:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def price0fr23:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def price0fr24:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def price0fr25:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 8)
private noncomputable def price0fr26:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def price0fr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 128)
private noncomputable def price0fr28:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def price0fr29:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price0fr30:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def price0fr31:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def price0fr32:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def price0fr33:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def price0fr34:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def price0fr35:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def price0fr36:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def price0fr37:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def price0fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def price0fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 15))))) (.mul 2 (.v 8))
private noncomputable def price0fr40:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 15))) (.mul 2 (.v 14))
private noncomputable def price0fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price0fr42:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def price0fr43:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def price0fr44:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def price0fr45:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def price0fr46:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def price0fr47:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def price0fr48:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def price0fr49:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def price0fr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 15))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price0fr51:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def price0fr52:FQ.R:=.le (.v 8) (.k 479)
private noncomputable def price0fr53:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def price0fr54:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def price0fr55:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def price0fr56:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def price0fr57:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def price0fr58:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def price0fr59:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 0)
private noncomputable def price0fr60:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def price0fr61:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def price0fr62:FQ.R:=.le (.add (.k 479) (.k 1)) (.v 8)
private noncomputable def price0fr63:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def price0fr64:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 128)
private noncomputable def price0fr65:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price0fr66:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def price0fr67:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def price0fr68:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 15))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def price0fr69:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def price0fr70:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def price0fr71:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def price0fr72:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def price0fr73:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 128))
private noncomputable def price0fr74:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def price0fr75:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 128))
private noncomputable def price0fr76:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def price0fr77:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price0fr78:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def price0fr79:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def price0fr80:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def price0fr81:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def price0fr82:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def price0fr83:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def price0fr84:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 14)))
private noncomputable def price0fr85:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def price0fr86:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def price0fr87:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def price0fr88:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 14))) (.k 1)) (.v 3)
private noncomputable def price0fr89:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 15))
private noncomputable def price0fr90:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 14))))) (.mul 2 (.v 8))
private noncomputable def price0fr91:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 14))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def price0fr92:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def price0fr93:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def price0fr94:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def price0fr95:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price0fr96:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def price0fr97:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def price0fr98:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def price0fr99:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def price0fr100:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def price0fr101:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 128))
private noncomputable def price0fr102:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def price0fr103:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1856333212 (.sub (.v 0) (.v 1))) (.mul 1750982119 (.v 1))) (.mul (-1644500558) (.v 2))) (.mul 507145820 (.v 3))) (.mul 851673963 (.sub (.v 4) (.v 5)))) (.mul (-1358812763) (.v 6))) (.mul 479419312 (.v 7))) (.mul 10 (.v 6))) (.mul 24721644 (.v 8))) (.mul 351891787 (.v 9))) (.mul (-798233262) (.v 10))) (.mul 233610604 (.v 11))) (.mul 42686987 (.v 12))) (.mul 14497267 (.v 13))) (.mul 38933434 (.v 14))) (.k 0)
private noncomputable def price0fr104:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def price0fr105:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def price0fr106:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 7)
private noncomputable def price0fr107:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def price0fr108:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def price0fr109:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def price0fr110:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def price0fr111:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def price0fr112:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def price0fr113:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def price0fr114:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def price0fr115:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def price0fr116:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price0fr117:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def price0fr118:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 128)
private noncomputable def price0fr119:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def price0fr120:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def price0fr121:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 128))
private noncomputable def price0fr122:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def price0fr123:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def price0fr124:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def price0fr125:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price0fr126:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def price0fr127:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def price0fr128:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def price0fr129:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def price0fr130:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def price0fr131:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def price0fr132:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def price0fr133:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def price0fr134:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def price0fr135:FQ.R:=.le (.mul 2 (.k 128)) (.v 12)
private noncomputable def price0fr136:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)
private noncomputable def price0fr137:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def price0fr138:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def price0fr139:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def price0fr140:FQ.R:=.le (.mul 7 (.k 128)) (.v 14)
private noncomputable def price0fr141:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def price0fr142:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price0fr143:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def price0fr144:FQ.R:=.le (.mul 4 (.k 128)) (.v 12)
private noncomputable def price0fr145:FQ.R:=.le (.mul 3 (.k 128)) (.v 13)
private noncomputable def price0fr146:FQ.R:=.le (.mul 15 (.k 128)) (.v 14)
private noncomputable def price0fr147:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def price0fr148:FQ.R:=.le (.mul 3 (.v 15)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def price0fr149:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def price0fr150:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def price0fr151:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def price0fr152:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price0fr153:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def price0fr154:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def price0fr155:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 13)
private noncomputable def price0fr156:FQ.R:=.le (.mul 2 (.k 128)) (.v 10)
private noncomputable def price0fr157:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def price0fr158:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def price0fr159:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 13)
private noncomputable def price0fr160:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def price0fr161:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 128))
private noncomputable def price0fr162:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def price0fr163:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def price0fr164:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def price0fr165:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def price0fr166:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def price0fr167:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def price0fr168:FQ.R:=.eq (.v 10) (.mul 3 (.k 128))
private noncomputable def price0fr169:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def price0fr170:FQ.R:=.le (.mul 4 (.k 128)) (.v 7)
private noncomputable def price0fr171:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def price0fr172:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def price0fr173:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def price0fr174:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def price0fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 128))
private noncomputable def price0fr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 128))
private noncomputable def price0fr177:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def price0fr178:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def price0fr179:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def price0fr180:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 2 (.k 128))
private noncomputable def price0fr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 3 (.k 128))
private noncomputable def price0fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 4 (.k 128))
private noncomputable def price0fr183:FQ.R:=.le (.mul 3 (.k 128)) (.v 14)
private noncomputable def price0fr184:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def price0fr185:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 128))
private noncomputable def price0fr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def price0fr187:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price0fr188:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def price0fr189:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def price0fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 128))
private noncomputable def price0fr191:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price0fr192:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def price0fr193:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def price0fr194:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def price0fr195:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def price0fr196:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def price0fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 128))
private noncomputable def price0fr198:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def price0fr199:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def price0fr200:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 8)
private noncomputable def price0fr201:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def price0fr202:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def price0fr203:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def price0fr204:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def price0fr205:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def price0fr206:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def price0fr207:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def price0fr208:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price0fr209:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def price0fr210:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def price0fr211:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 42))
private noncomputable def price0fr212:FQ.R:=.le (.mul 5 (.v 16)) (.add (.add (.sub (.add (.mul 4 (.v 10)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def price0fr213:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def price0fr214:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price0fr215:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def price0fr216:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price0fr217:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def price0fr218:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def price0fr219:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def price0fr220:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def price0fr221:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def price0fr222:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price0fr223:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price0fr224:FQ.R:=.eq (.v 10) (.mul 2 (.k 128))
private noncomputable def price0fr225:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def price0fr226:FQ.R:=.le (.mul 4 (.k 128)) (.v 10)
private noncomputable def price0fr227:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1861387531 (.sub (.v 0) (.v 1))) (.mul 1714236277 (.v 1))) (.mul (-1642905854) (.v 2))) (.mul 498890462 (.v 3))) (.mul 858617053 (.sub (.v 4) (.v 5)))) (.mul (-1357500495) (.v 6))) (.mul 499773498 (.v 7))) (.mul 24697785 (.v 8))) (.mul 359825042 (.v 9))) (.mul 242416276 (.v 10))) (.mul 42570387 (.v 11))) (.mul 10479192 (.v 12))) (.mul 40401046 (.v 13))) (.k 0)
private noncomputable def price0fr228:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def price0fr229:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def price0fr230:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def price0fr231:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1861387531 (.sub (.v 0) (.v 1))) (.mul 1714236277 (.v 1))) (.mul (-1642905854) (.v 2))) (.mul 498890462 (.v 3))) (.mul 858617053 (.sub (.v 4) (.v 5)))) (.mul (-1357500495) (.v 6))) (.mul 499773498 (.v 7))) (.mul 1642935864 (.v 6))) (.mul 24697785 (.v 8))) (.mul 359825042 (.v 9))) (.mul (-807726815) (.v 10))) (.mul 242416276 (.v 11))) (.mul 42570387 (.v 12))) (.mul 10479192 (.v 13))) (.mul 40401046 (.v 14))) (.k 0)
private noncomputable def price0fr232:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 15)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 15))
private noncomputable def price0fr233:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 128))
private noncomputable def price0fr234:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def price0fr235:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def price0fr236:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def price0fr237:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def price0fr238:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def price0fr239:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def price0fr240:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def price0fr241:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def price0fr242:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def price0fr243:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 6)) (.v 8)) (.v 3))
private noncomputable def price0fr244:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def price0fr245:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def price0fr246:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.v 4)) (.v 8))
private noncomputable def price0fr247:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 7))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 5))
private noncomputable def price0fr248:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 42))
private noncomputable def price0fr249:FQ.R:=.le (.v 5) (.k 373)
private noncomputable def price0fr250:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def price0fr251:FQ.R:=.le (.v 8) (.k 399)
private noncomputable def price0fr252:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 8)
private noncomputable def price0fr253:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 42))
private noncomputable def price0fr254:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
@[reducible] private noncomputable def price0frc0:List FQ.C:=[⟨[price0fr48,price0fr49],[1,1]⟩,⟨[price0fr59,price0fr60],[1,1]⟩,⟨[price0fr49,price0fr48],[1,1]⟩,⟨[price0fr162,price0fr163],[1,1]⟩]
private theorem price0frk0:FQ.allOk 1 price0frc0=true:=by decide +kernel
@[reducible] private noncomputable def price0frc1:List FQ.C:=[⟨[price0fr150,price0fr49,price0fr151],[1,1,1]⟩,⟨[price0fr150,price0fr210,price0fr211],[1,1,1]⟩]
private theorem price0frk1:FQ.allOk 2 price0frc1=true:=by decide +kernel
@[reducible] private noncomputable def price0frc2:List FQ.C:=[⟨[price0fr42,price0fr71,price0fr72,price0fr73,price0fr74],[4,4,4,1,4]⟩,⟨[price0fr205,price0fr8,price0fr206,price0fr207,price0fr208,price0fr201,price0fr209],[7,6,8,2,3,3,12]⟩,⟨[price0fr205,price0fr2,price0fr215,price0fr216,price0fr217,price0fr218],[2,1,1,1,(-3),1]⟩,⟨[price0fr205,price0fr8,price0fr206,price0fr207,price0fr208,price0fr201,price0fr253],[19,6,8,2,3,3,12]⟩]
private theorem price0frk2:FQ.allOk 6 price0frc2=true:=by decide +kernel
@[reducible] private noncomputable def price0frc3:List FQ.C:=[⟨[price0fr8,price0fr21,price0fr22,price0fr42,price0fr43,price0fr44,price0fr45,price0fr46,price0fr47],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[price0fr21,price0fr22,price0fr20,price0fr42,price0fr171,price0fr172,price0fr173,price0fr174,price0fr175],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[price0fr21,price0fr22,price0fr20,price0fr42,price0fr171,price0fr172,price0fr173,price0fr174,price0fr176],[14,6,1,2,2,2,5,(-1),1]⟩]
private theorem price0frk3:FQ.allOk 8 price0frc3=true:=by decide +kernel
@[reducible] private noncomputable def price0frc4:List FQ.C:=[⟨[price0fr241,price0fr42,price0fr242,price0fr243,price0fr244,price0fr245,price0fr246,price0fr247,price0fr248,price0fr249],[20,42,42,25,50,(-10),15,1,5,2]⟩]
private theorem price0frk4:FQ.allOk 9 price0frc4=true:=by decide +kernel
@[reducible] private noncomputable def price0frc5:List FQ.C:=[⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr21,price0fr3,price0fr5,price0fr7,price0fr8,price0fr10,price0fr28,price0fr62,price0fr63],[1,479419312,42686987,14497267,507138800,1750982119,58847368,105351093,233610604,351891787,851673963,851673963,38933434,24721644,507145820]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr21,price0fr3,price0fr5,price0fr7,price0fr8,price0fr10,price0fr28,price0fr62,price0fr63],[1,499773498,42570387,10479192,498883442,1714236277,74328252,147151254,242416276,359825042,858617053,858617053,40401046,24697785,498890462]⟩]
private theorem price0frk5:FQ.allOk 14 price0frc5=true:=by decide +kernel
@[reducible] private noncomputable def price0frc6:List FQ.C:=[⟨[price0fr0,price0fr1,price0fr2,price0fr3,price0fr4,price0fr5,price0fr6,price0fr7,price0fr8,price0fr9,price0fr10,price0fr11,price0fr12,price0fr13,price0fr14,price0fr15],[1,479419312,707270305,105347583,3510,233610604,24721644,351891787,315111479,536569504,315107969,507135290,(-507138800),42686987,14497267,38933434]⟩,⟨[price0fr0,price0fr1,price0fr2,price0fr3,price0fr4,price0fr6,price0fr7,price0fr8,price0fr9,price0fr10,price0fr11,price0fr12,price0fr13,price0fr14,price0fr16,price0fr17],[1,479419312,707270305,105347583,3510,24721644,351891787,315111479,536569504,315107969,507135290,(-507138800),42686987,14497267,233610604,38933434]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr23,price0fr3,price0fr32,price0fr69,price0fr34,price0fr10,price0fr11,price0fr64,price0fr16,price0fr17],[2,958838624,85373974,28994534,983618185,3057723264,72158897,210702186,308237270,16481096,1055763042,642323269,2003157400,(-418383870),467221208,77866868]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr23,price0fr3,price0fr5,price0fr32,price0fr69,price0fr34,price0fr10,price0fr11,price0fr70,price0fr17],[2,958838624,85373974,28994534,983618185,3057723264,72158897,210702186,467221208,308237270,16481096,1055763042,642323269,2003157400,418383870,77866868]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr6,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr79],[3,1438257936,128060961,1014270580,4047562176,191092541,507145820,700831812,74164932,(-126786455),43491801,116800302,3062167709,2904918394,2555021889,1055675361]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr80,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr81],[1,479419312,42686987,1750975099,105351093,233610604,24721644,351891787,7020,(-126784700),14497267,38933434,1358812763,1644500558,851673963,507145820]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr21,price0fr42,price0fr4,price0fr5,price0fr6,price0fr7,price0fr34,price0fr75,price0fr76,price0fr28,price0fr78,price0fr86],[4,1917677248,170747948,4707665202,5020141882,2296235194,2717639566,934442416,98886576,1407567148,727585850,851673963,57989068,155733736,3406695852,6124335418]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr75,price0fr76,price0fr28,price0fr96,price0fr97,price0fr78,price0fr98,price0fr24],[4,1917677248,170747948,7003928476,421404372,934442416,98886576,1407567148,851673963,57989068,155733736,6578002232,2717639566,3406695852,5435251052,6124335418]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr99,price0fr75,price0fr76,price0fr28,price0fr96,price0fr78,price0fr98,price0fr100],[4,1917677248,170747948,4975345196,421404372,934442416,98886576,1407567148,2028583280,851673963,57989068,155733736,(-885860180),3406695852,5435251052,3406695852]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr42,price0fr4,price0fr6,price0fr32,price0fr92,price0fr34,price0fr80,price0fr75,price0fr16,price0fr17],[12,5753031744,512243844,173967204,2319833356,18519059224,172808608,1437021724,296659728,4222701444,1774684668,13985919800,11657109280,2555021889,2803327248,467201208]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr6,price0fr32,price0fr92,price0fr34,price0fr80,price0fr101,price0fr102],[12,5753031744,512243844,173967204,2319833356,18519059224,172808608,1437021724,2803327248,296659728,4222701444,1774684668,13985919800,11657109280,2555021889,467201208]⟩,⟨[price0fr227,price0fr1,price0fr2,price0fr3,price0fr4,price0fr5,price0fr6,price0fr7,price0fr8,price0fr9,price0fr10,price0fr11,price0fr12,price0fr13,price0fr14,price0fr15],[1,499773498,679294737,147147744,3510,242416276,24697785,359825042,322569485,536054588,322565975,498879932,(-498883442),42570387,10479192,40401046]⟩,⟨[price0fr227,price0fr1,price0fr2,price0fr3,price0fr4,price0fr6,price0fr7,price0fr8,price0fr9,price0fr10,price0fr11,price0fr12,price0fr13,price0fr14,price0fr16,price0fr17],[1,499773498,679294737,147147744,3510,24697785,359825042,322569485,536054588,322565975,498879932,(-498883442),42570387,10479192,242416276,40401046]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr23,price0fr3,price0fr32,price0fr69,price0fr34,price0fr10,price0fr11,price0fr64,price0fr16,price0fr17],[2,999546996,85140774,20958384,1012938223,3060742498,96400037,294302508,324485524,16465190,1109324220,632922669,1985692324,(-414097131),484832552,80802092]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr23,price0fr3,price0fr5,price0fr32,price0fr69,price0fr34,price0fr10,price0fr11,price0fr70,price0fr17],[2,999546996,85140774,20958384,1012938223,3060742498,96400037,294302508,484832552,324485524,16465190,1109324220,632922669,1985692324,414097131,80802092]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr6,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr79],[6,2998640988,255422322,1995519728,8174982414,114873400,997780924,1454497656,148186710,(-249445231),62875152,242406276,6149483242,5866311428,5151702318,2158950252]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr20,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr81],[2,999546996,85140774,14040,3428472554,294302508,484832552,49395570,719650084,(-249445231),20958384,80802092,2715015030,3285811708,1717234106,997780924]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr21,price0fr42,price0fr4,price0fr5,price0fr6,price0fr7,price0fr34,price0fr75,price0fr76,price0fr28,price0fr78,price0fr86],[4,1999093992,170281548,4730507014,4987931670,2126410014,2715015030,969665104,98791140,1439300168,699494966,858617053,41916768,161604184,3434468212,6149483242]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr75,price0fr76,price0fr28,price0fr24,price0fr96,price0fr97,price0fr78,price0fr98],[4,1999093992,170281548,6856945108,588605016,969665104,98791140,1439300168,858617053,41916768,161604184,6149483242,6571623416,2715015030,3434468212,5430001980]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr229,price0fr32,price0fr80,price0fr75,price0fr76,price0fr28,price0fr77,price0fr230,price0fr56],[2,999546996,85140774,3428458514,294302508,484832552,49395570,277933938,719650084,14040,(-249441721),20958384,80802092,2715000990,997780924,3285811708]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr99,price0fr75,price0fr76,price0fr28,price0fr100,price0fr96,price0fr78,price0fr98],[4,1999093992,170281548,4861383260,588605016,969665104,98791140,1439300168,1995561848,858617053,41916768,161604184,3434468212,(-853968492),3434468212,5430001980]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr4,price0fr6,price0fr32,price0fr92,price0fr34,price0fr80,price0fr75,price0fr16,price0fr17],[12,5997281976,510844644,125750304,2333911580,18236839504,326121076,1439693972,296373420,4317900504,1667603628,13956094360,11743098608,2575851159,2908995312,484812552]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr4,price0fr5,price0fr6,price0fr32,price0fr92,price0fr34,price0fr80,price0fr101,price0fr102],[12,5997281976,510844644,125750304,2333911580,18236839504,326121076,1439693972,2908995312,296373420,4317900504,1667603628,13956094360,11743098608,2575851159,484812552]⟩]
private theorem price0frk6:FQ.allOk 15 price0frc6=true:=by decide +kernel
@[reducible] private noncomputable def price0frc7:List FQ.C:=[⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr22,price0fr23,price0fr24,price0fr3,price0fr5,price0fr25,price0fr10,price0fr26,price0fr27,price0fr28,price0fr29],[18,8629547616,768365766,260950806,14658839378,47656474153,2727659453,2014297642,1852556740,1896319674,4204990872,93097805,5905606732,31359305640,(-5987269670),700801812,351891787]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr32,price0fr33,price0fr34,price0fr10,price0fr27,price0fr28,price0fr35],[2,958838624,85373974,28994534,143106576,804273742,210702186,467221208,2003157400,72158897,236078373,16481096,1860036784,714482166,(-919173220),77866868,2003157400]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr2,price0fr21,price0fr23,price0fr3,price0fr5,price0fr31,price0fr36,price0fr32,price0fr26,price0fr27,price0fr28,price0fr37,price0fr38],[2,958838624,85373974,28994534,707714230,1211746564,618055140,210702186,467221208,247216440,96427026,851673963,2497590280,(-500789350),77866868,147890389,24721644]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr21,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr10,price0fr26,price0fr27,price0fr28,price0fr39],[1,479419312,42686987,14497267,185405310,601073555,578706128,105351093,233610604,370824660,351891787,851673963,851673963,259929380,(-250394675),38933434,12360822]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr2,price0fr21,price0fr24,price0fr3,price0fr5,price0fr36,price0fr32,price0fr26,price0fr27,price0fr28,price0fr37,price0fr40,price0fr41],[2,958838624,85373974,28994534,707686150,222936964,28080,210702186,467221208,838048266,851673963,1755969040,(-500789350),77866868,147890389,370810620,24721644]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr21,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr10,price0fr27,price0fr28,price0fr50,price0fr51,price0fr52,price0fr53],[229,109787022448,9775320023,3319874143,205654587292,24125400297,53496828316,232592577655,80583219223,387211877547,291122607537,(-100227575950),8915756386,4009103038,124409789500,2356949600,88135665385]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr3,price0fr5,price0fr31,price0fr32,price0fr27,price0fr28,price0fr37,price0fr50,price0fr54,price0fr51,price0fr55,price0fr56,price0fr57],[420,201356111040,17928534540,6088852140,44247459060,98116453680,510255558720,178851532230,(-119713253495),16352042280,31056981690,4835943681,237067706,62931314100,126936079830,690690234360,545336303525]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr21,price0fr3,price0fr5,price0fr31,price0fr32,price0fr34,price0fr27,price0fr28,price0fr37,price0fr50,price0fr51,price0fr52,price0fr58],[20,9588386240,853739740,289945340,35994569946,2107021860,4672212080,68133917040,8516739630,68884581106,(-21291849075),778668680,1478903890,851673963,40957521380,1208915046,45966695661]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr34,price0fr10,price0fr27,price0fr28,price0fr50,price0fr61],[1,479419312,42686987,14497267,256965618,678547347,105351093,233610604,988865760,351891787,357241083,435585512,604457523,(-309020550),38933434,12360822,234503500]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr7,price0fr8,price0fr34,price0fr10,price0fr64,price0fr28,price0fr65,price0fr66,price0fr67],[9,4314773808,384182883,130475403,2477501522,13028986443,948159837,2102495436,3167026083,3215169747,3920269608,5440117707,20601370,350400906,12360822,65924384,7778126100]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr34,price0fr10,price0fr26,price0fr27,price0fr28,price0fr68],[1,479419312,42686987,14497267,269678558,764016747,105351093,233610604,865257540,351891787,357241083,410159632,604457523,12712940,(-250394675),38933434,12360822]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr87,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89],[6,2876515872,256121922,8004546714,1865270064,926061250,1558167808,1401663624,2111350722,148329864,2870398909,86983602,233600604,3634332116,5110043778,12594773852,6371551858]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr90],[6,2876515872,256121922,7782051918,4238547888,629401522,1261508080,1401663624,2111350722,2870398909,86983602,233600604,4820971028,5110043778,14968051676,6371551858,74164932]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr65],[6,2876515872,256121922,7782051918,3496898568,876617962,1508724520,1401663624,2111350722,3303027679,86983602,233600604,3832105268,5110043778,16204133876,5135469658,74164932]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr91],[6,2876515872,256121922,7782051918,2755249248,1123834402,1755940960,1401663624,2111350722,3364831789,86983602,233600604,2843239508,5110043778,15956917436,5382686098,74164932]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr3,price0fr5,price0fr6,price0fr92,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr93,price0fr94,price0fr95],[18,8629547616,768365766,14406875205,1275546162,1896319674,4204990872,93097805,30242131980,1759458935,260950806,700801812,8292295594,29601010044,18430918516,1759458935,351891787]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr82,price0fr3,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr106,price0fr16,price0fr107,price0fr108],[1,42686987,14497267,1358812753,392162336,507145820,105351093,233610604,24721644,351891787,792826595,1644500558,479419312,1384533976,38933434,851673963]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr106,price0fr16,price0fr116,price0fr117,price0fr108],[3,128060961,43491801,4076438259,985394467,191092541,507145820,700831812,74164932,1055675361,349896505,2904918394,1438257936,5167893568,126786455,116800302,3062167709]⟩,⟨[price0fr103,price0fr104,price0fr30,price0fr2,price0fr22,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr105,price0fr106,price0fr119,price0fr120,price0fr121,price0fr14,price0fr117],[3,43491801,1970712400,6508809403,2461247227,191092541,507145820,700831812,74164932,1055675361,443671167,1438257936,956441850,2105725859,(-126786455),128060961,116800302]⟩,⟨[price0fr103,price0fr1,price0fr2,price0fr3,price0fr13,price0fr6,price0fr36,price0fr32,price0fr142,price0fr9,price0fr131,price0fr143,price0fr144,price0fr145,price0fr146,price0fr56,price0fr147],[1,479419312,1603098760,105351093,233610604,24721644,1210936424,351891787,7030,147876329,(-507145820),798233262,42686987,14497267,38933434,1644500558,507145820]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr21,price0fr42,price0fr115,price0fr13,price0fr6,price0fr36,price0fr32,price0fr92,price0fr148,price0fr143,price0fr144,price0fr145,price0fr146,price0fr149],[2,958838624,2573690482,1266846412,148553245,359255431,467221208,49443288,143935024,703783574,295780778,779706451,1596466524,85373974,28994534,77866868,2698374784]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr131,price0fr143,price0fr144,price0fr145,price0fr146,price0fr96,price0fr78,price0fr152],[3,1438257936,1014270550,4047562176,191092541,507145820,700831812,74164932,1055675361,(-507145820),2394699786,128060961,43491801,116800302,2904918394,2555021889,3062167709]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr21,price0fr23,price0fr3,price0fr5,price0fr87,price0fr111,price0fr34,price0fr10,price0fr11,price0fr228,price0fr64,price0fr28,price0fr95],[18,8995922964,766266966,188625456,14056965516,4817027942,2648722572,4363492968,84735088,1883860298,3356886634,3102637820,16091624158,15494727734,(-6012727675),727218828,359825042]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr32,price0fr33,price0fr34,price0fr10,price0fr27,price0fr28,price0fr35],[2,999546996,85140774,20958384,158511988,717842076,294302508,484832552,1985692324,96400037,228085487,16465190,1827166296,729322706,(-910520212),80802092,1985692324]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr2,price0fr21,price0fr23,price0fr3,price0fr5,price0fr31,price0fr36,price0fr32,price0fr26,price0fr27,price0fr28,price0fr37,price0fr38],[2,999546996,85140774,20958384,652451110,1179528640,617458665,294302508,484832552,246977850,111864041,858617053,2479648024,(-496423081),80802092,138966969,24697785]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr21,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr10,price0fr26,price0fr27,price0fr28,price0fr39],[2,999546996,85140774,20958384,370452735,1146406810,1156306952,294302508,484832552,740933550,719650084,1717234106,1717234106,503825224,(-496423081),80802092,24697785]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr2,price0fr21,price0fr24,price0fr3,price0fr5,price0fr36,price0fr32,price0fr26,price0fr27,price0fr28,price0fr37,price0fr40,price0fr41],[2,999546996,85140774,20958384,652423030,191673400,28080,294302508,484832552,852769511,858617053,1738742554,(-496423081),80802092,138966969,370452735,24697785]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr21,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr10,price0fr27,price0fr28,price0fr50,price0fr51,price0fr52,price0fr53],[229,114448131042,9748618623,2399734968,206236226184,33697637166,55513327204,227611155601,82399934618,385838361613,291230833375,(-98183899900),9251839534,3927355996,121395443962,2198919227,86577324079]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr3,price0fr5,price0fr31,price0fr32,price0fr27,price0fr28,price0fr37,price0fr50,price0fr54,price0fr51,price0fr55,price0fr56,price0fr57],[420,209904869160,17879562540,4401260640,61803526680,101814835920,490366987500,180309581130,(-112978175635),16968439320,29183063490,4597645593,392592838,42769171260,128444232630,690020458680,545199015745]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr21,price0fr3,price0fr5,price0fr31,price0fr32,price0fr34,price0fr27,price0fr28,price0fr37,price0fr50,price0fr51,price0fr52,price0fr58],[20,9995469960,851407740,209583840,37608437846,2943025080,4848325520,68689364240,8586170530,70466554926,(-21465426325),808020920,1389669690,858617053,41539213940,1223278406,47609630291]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr34,price0fr10,price0fr27,price0fr28,price0fr50,price0fr61],[2,999546996,85140774,20958384,528978763,1254597680,294302508,484832552,1975822800,719650084,729322706,839254896,1223278406,(-617444625),80802092,24697785,484086176]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr7,price0fr8,price0fr34,price0fr10,price0fr64,price0fr28,price0fr65,price0fr66,price0fr67],[18,8995922964,766266966,188625456,5090112667,25122138720,2648722572,4363492968,6476850756,6563904354,7553294064,11009505654,41162975,727218828,24697785,131721520,15401452416]⟩]
private theorem price0frk7:FQ.allOk 16 price0frc7=true:=by decide +kernel
@[reducible] private noncomputable def price0frc8:List FQ.C:=[⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr34,price0fr10,price0fr26,price0fr27,price0fr28,price0fr68],[2,999546996,85140774,20958384,538848287,1471966958,294302508,484832552,1728844950,719650084,729322706,819515848,1223278406,9869524,(-496423081),80802092,24697785]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr87,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89],[12,5997281976,510844644,15993632520,3902281188,1316449340,3082264388,2908995312,4317900504,296373420,5774081705,125750304,484812552,7385812696,10303404636,25289470948,12792922184]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr90],[12,5997281976,510844644,15549072390,8644255908,723702500,2489517548,2908995312,4317900504,5774081705,125750304,484812552,9756800056,10303404636,30031445668,12792922184,148186710]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr65],[6,2998640988,255422322,7774536195,3581194404,608829100,1491736624,1454497656,2158950252,3319252090,62875152,242406276,3890488628,5151702318,16250612084,5161571842,74093355]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr91],[12,5997281976,510844644,15549072390,5680521708,1711613900,3477428948,2908995312,4317900504,6761993105,125750304,484812552,5805154456,10303404636,32007268468,10817099384,148186710]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr3,price0fr5,price0fr6,price0fr92,price0fr34,price0fr75,price0fr76,price0fr28,price0fr24,price0fr56,price0fr93,price0fr94,price0fr95],[36,17991845928,1532533932,29327999472,5297445144,8726985936,169470176,77656273900,15943767928,7727553477,377250912,1454437656,16517212228,43200842816,53942560832,3598250420,719650084]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr2,price0fr22,price0fr3,price0fr13,price0fr6,price0fr7,price0fr32,price0fr92,price0fr106,price0fr16,price0fr219,price0fr107,price0fr108],[2,85140774,20958384,3999269232,2714940970,294302508,484832552,49395570,359923493,359726591,997780924,999546996,2818561578,570870738,80802092,1717234106]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr2,price0fr22,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr105,price0fr106,price0fr16,price0fr219,price0fr116,price0fr117,price0fr108],[6,255422322,62875152,7058008786,3319897400,114873400,997780924,1454497656,148186710,2158950252,833801814,2998640988,10451246582,1712612214,249445231,242406276,6149483242]⟩,⟨[price0fr231,price0fr104,price0fr2,price0fr3,price0fr13,price0fr6,price0fr32,price0fr105,price0fr106,price0fr16,price0fr219,price0fr232,price0fr119,price0fr120,price0fr121,price0fr14,price0fr117],[4,41916768,9380467414,89714554,969665104,98791140,1439300168,555867876,1999093992,321983652,4020193692,498890462,1553796920,2379561754,(-249445231),170281548,161604184]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr23,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr142,price0fr131,price0fr164,price0fr143,price0fr144,price0fr145,price0fr146],[6,2998640988,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,(-997780924),2933155714,4846360890,255422322,62875152,242406276]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr21,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr219,price0fr143,price0fr185,price0fr15,price0fr129,price0fr235,price0fr78,price0fr237],[3,1499320494,127711161,4514880145,1705369138,2146822900,727248828,74093355,1079475126,856306107,2423180445,(-536705725),31437576,121203138,4722674059,2575851159,4943797314]⟩]
private theorem price0frk8:FQ.allOk 16 price0frc8=true:=by decide +kernel
@[reducible] private noncomputable def price0frc9:List FQ.C:=[⟨[price0fr0,price0fr1,price0fr18,price0fr82,price0fr4,price0fr5,price0fr6,price0fr7,price0fr83,price0fr34,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr84,price0fr85,price0fr86],[1,479419312,42686987,2047418733,105351093,233610604,24721644,351891787,1750975099,507138800,14497267,38933434,851673963,715957386,851673963,1750975099,1750975099,3607301291]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr106,price0fr16,price0fr112,price0fr113,price0fr114],[10,426869870,144972670,13588127530,7367538502,4607054662,2678420276,3731931206,2336106040,247216440,1536469189,1982448681,1517280756,4794193120,9060531336,598101053,389334340,6124335418]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr106,price0fr16,price0fr118,price0fr117,price0fr114],[10,426869870,144972670,13588127530,7367538502,4607054662,2678420276,3731931206,2336106040,247216440,1536469189,1982448681,1517280756,4794193120,9060531336,598101053,389334340,6124335418]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr22,price0fr3,price0fr13,price0fr122,price0fr32,price0fr105,price0fr123,price0fr106,price0fr119,price0fr120,price0fr124,price0fr125,price0fr117],[1,42686987,14497267,900117672,2530664612,1546053457,105351093,233610604,24721644,351891787,73725457,24721644,479419312,318813950,433973437,803805548,176229743,38933434]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr16,price0fr131,price0fr14,price0fr127,price0fr132,price0fr129,price0fr133],[6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,(-1014291640),256121922,86983602,3062167709,233600604,3062167709]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr16,price0fr131,price0fr137,price0fr135,price0fr15,price0fr136,price0fr133],[6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,(-1014291640),3062167709,256121922,86983602,233600604,3062167709]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr16,price0fr131,price0fr141,price0fr135,price0fr139,price0fr140,price0fr133],[6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,(-1014291640),3062167709,256121922,86983602,233600604,3062167709]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr106,price0fr131,price0fr158,price0fr159,price0fr156,price0fr160,price0fr133,price0fr161],[6,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,2876515872,(-1014291640),256121922,86983602,1328343228,233600604,3062167709,2251860977]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr9,price0fr131,price0fr164,price0fr159,price0fr156,price0fr160,price0fr165,price0fr166,price0fr167],[6,4933459494,4875707328,382185082,1014291640,1401663624,148329864,1166037345,945313377,3219417024,(-1014291640),2904918394,86983602,1328343228,233600604,256121922,554184810,(-2876515872)]⟩,⟨[price0fr103,price0fr2,price0fr3,price0fr13,price0fr6,price0fr36,price0fr32,price0fr142,price0fr9,price0fr131,price0fr159,price0fr160,price0fr165,price0fr166,price0fr168,price0fr169,price0fr56,price0fr147],[3,4809296280,316053279,700831812,74164932,3632809272,1055675361,21090,443628987,(-1521437460),43491801,116800302,128060961,277092405,(-184752302),479419312,4933501674,1521437460]⟩,⟨[price0fr103,price0fr30,price0fr21,price0fr42,price0fr115,price0fr13,price0fr6,price0fr36,price0fr32,price0fr92,price0fr148,price0fr159,price0fr160,price0fr165,price0fr166,price0fr168,price0fr169,price0fr149],[6,7721071446,3800539236,445659735,1077766293,1401663624,148329864,431805072,2111350722,887342334,2339119353,86983602,233600604,256121922,554184810,(-369504604),958838624,8095124352]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr131,price0fr159,price0fr160,price0fr165,price0fr166,price0fr168,price0fr169,price0fr96,price0fr78,price0fr152],[3,1014270550,4047562176,191092541,507145820,700831812,74164932,1055675361,(-507145820),43491801,116800302,128060961,277092405,(-184752302),479419312,2904918394,2555021889,3062167709]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr9,price0fr106,price0fr131,price0fr164,price0fr159,price0fr160,price0fr165,price0fr166,price0fr170],[6,4933459494,4875707328,382185082,1014291640,1401663624,148329864,1166037345,945313377,3219417024,1548172644,(-1014291640),2904918394,86983602,233600604,256121922,554184810,1328343228]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr178,price0fr179,price0fr180,price0fr14,price0fr117],[2,958838624,28994534,1789458900,811255968,1645631026,467221208,49443288,433495601,270287973,387590660,1035048008,928166606,454450912,(-1315757266),210510393,85373974,77866868]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr104,price0fr30,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr179,price0fr181,price0fr136],[10,4794193120,426869870,144972670,9856196324,3635607296,875123456,6410351482,2336106040,247216440,2849154373,669763497,2392404212,4266338216,3731931206,(-6124335418),598101053,389334340]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr179,price0fr182,price0fr14,price0fr127,price0fr183],[10,4794193120,9856196324,3635607296,875123456,6410351482,2336106040,247216440,2849154373,669763497,2392404212,4266338216,3731931206,(-6124335418),598101053,426869870,144972670,389334340]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr30,price0fr21,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr123,price0fr16,price0fr184,price0fr185,price0fr15,price0fr129,price0fr186],[3,1438257936,128060961,7760207510,6539393350,1540279933,1856333212,700831812,74164932,1055675361,9587664639,4047562176,5700424566,(-4047562176),547807241,43491801,116800302,3683769251]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr123,price0fr16,price0fr184,price0fr185,price0fr15,price0fr129,price0fr187],[1,479419312,42686987,1029737420,934199050,202026961,307378054,233610604,24721644,351891787,393291063,414988342,31743422,(-414988342),26902572,14497267,38933434,329075333]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr22,price0fr3,price0fr13,price0fr122,price0fr105,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr190,price0fr14,price0fr117,price0fr191],[162,77665928544,2348557254,120224084639,37461301966,17066877066,37844917848,837880245,17544788529,29585377549,83230570687,236779345172,45454405588,269950196040,(-53885427030),6915291894,6307216308,3167026083]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr21,price0fr22,price0fr3,price0fr13,price0fr32,price0fr184,price0fr143,price0fr190,price0fr14,price0fr117,price0fr37,price0fr192,price0fr193,price0fr194,price0fr195],[30,14382579360,434918010,324501520146,324555274066,3160532790,7008318120,12775109445,173394218250,370735434360,(-70118406030),1280609610,1168003020,2218355835,57798143050,49281262820,6631481238,12521313156]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr109,price0fr13,price0fr32,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr198,price0fr199,price0fr200,price0fr56,price0fr201],[538,257927589856,7799529646,353860543832,125682504952,229100296047,25332340494,126657920330,581435973640,(-119878095160),22965599006,20946187492,39782514641,352854460310,5166698237,2966847998,531886839894,56678888034]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr21,price0fr109,price0fr3,price0fr13,price0fr32,price0fr179,price0fr202,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr200,price0fr203],[6,2876515872,86983602,8152876518,5060721476,689056286,7406068066,1401663624,2555021889,(-689056286),3731931206,3411287000,(-760718730),256121922,233600604,443671167,148329864,6773961508]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr2,price0fr3,price0fr13,price0fr7,price0fr184,price0fr189,price0fr143,price0fr190,price0fr14,price0fr117,price0fr194,price0fr96,price0fr204,price0fr78],[3,1438257936,43491801,4076438259,1335084302,316053279,700831812,1055675361,644337617,2360398483,3683375020,(-751184025),128060961,116800302,37082466,(-4508092258),273512957,2555021889]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr2,price0fr3,price0fr13,price0fr32,price0fr196,price0fr212,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr213,price0fr56,price0fr214],[2,958838624,28994534,1411049452,707714230,210702186,467221208,851673963,82405480,499518056,3264916828,(-500789350),85373974,77866868,147890389,24721644,3783433996,1214000222]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr21,price0fr22,price0fr3,price0fr13,price0fr32,price0fr219,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr220,price0fr221],[6,2876515872,86983602,1196538798,3504976394,632106558,1401663624,2555021889,7558565752,6151502572,15569411898,11322213080,(-2244017370),256121922,233600604,443671167,3626745138,148329864]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr21,price0fr3,price0fr13,price0fr32,price0fr219,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr220,price0fr221],[6,2876515872,86983602,3504976394,1196538798,632106558,1401663624,2555021889,11063542146,6151502572,15569411898,11322213080,(-2244017370),256121922,233600604,443671167,3626745138,148329864]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr104,price0fr30,price0fr21,price0fr3,price0fr13,price0fr7,price0fr122,price0fr32,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr222,price0fr117],[3,1438257936,128060961,43491801,3408838345,377194155,316053279,700831812,703037046,74164932,352638315,616581753,593434982,1237888125,1173528519,2496736108,528689229,116800302]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr104,price0fr30,price0fr21,price0fr3,price0fr13,price0fr7,price0fr122,price0fr32,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr117,price0fr223],[3,1438257936,128060961,43491801,3408838345,377194155,316053279,700831812,703037046,74164932,352638315,616581753,593434982,1237888125,1173528519,2496736108,116800302,528689229]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr196,price0fr177,price0fr179,price0fr202,price0fr224,price0fr167,price0fr225],[42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,(-14623962918),3973900698,(-24656768024),(-20135611104),1635204228]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr196,price0fr177,price0fr179,price0fr202,price0fr168,price0fr169,price0fr225],[42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,(-14623962918),3973900698,(-17944897656),6711870368,1635204228]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr196,price0fr177,price0fr179,price0fr202,price0fr226,price0fr170,price0fr225],[42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,(-14623962918),3973900698,4521156920,20135611104,1635204228]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr82,price0fr4,price0fr5,price0fr6,price0fr7,price0fr83,price0fr34,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr84,price0fr85,price0fr86],[1,499773498,42570387,1918817211,147151254,242416276,24697785,359825042,1714229257,498883442,10479192,40401046,858617053,555417396,858617053,1714229257,1714229257,3575609768]⟩]
private theorem price0frk9:FQ.allOk 17 price0frc9=true:=by decide +kernel
@[reducible] private noncomputable def price0frc10:List FQ.C:=[⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr106,price0fr16,price0fr112,price0fr113,price0fr114],[10,425703870,104791920,2854353690,7475487448,4571608518,2241283414,3712795954,2424162760,246977850,1671977241,1926273179,1577874724,4997734980,9219433314,609171822,404010460,6149483242]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr106,price0fr16,price0fr118,price0fr117,price0fr114],[10,425703870,104791920,2854353690,7475487448,4571608518,2241283414,3712795954,2424162760,246977850,1671977241,1926273179,1577874724,4997734980,9219433314,609171822,404010460,6149483242]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr2,price0fr22,price0fr3,price0fr13,price0fr122,price0fr32,price0fr105,price0fr123,price0fr106,price0fr219,price0fr119,price0fr120,price0fr124,price0fr125,price0fr117],[2,85140774,20958384,5003878794,1582657410,294302508,484832552,49395570,719650084,129747228,49395570,999546996,1524011500,615906634,903745192,1590527764,348236371,80802092]⟩,⟨[price0fr231,price0fr1,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr105,price0fr16,price0fr219,price0fr131,price0fr14,price0fr127,price0fr132,price0fr129,price0fr133],[6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,(-997780924),255422322,62875152,3074741621,242406276,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr105,price0fr16,price0fr219,price0fr131,price0fr137,price0fr135,price0fr15,price0fr136,price0fr133],[6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,(-997780924),3074741621,255422322,62875152,242406276,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr105,price0fr16,price0fr219,price0fr131,price0fr141,price0fr135,price0fr139,price0fr140,price0fr133],[6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,(-997780924),3074741621,255422322,62875152,242406276,3074741621]⟩,⟨[price0fr231,price0fr2,price0fr22,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr105,price0fr106,price0fr219,price0fr131,price0fr158,price0fr159,price0fr156,price0fr160,price0fr133,price0fr161],[6,7058008786,3319897400,114873400,997780924,1454497656,148186710,2158950252,833801814,2998640988,1712612214,(-997780924),255422322,62875152,1364720202,242406276,3074741621,2271631595]⟩,⟨[price0fr231,price0fr20,price0fr2,price0fr23,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr142,price0fr131,price0fr164,price0fr159,price0fr156,price0fr160,price0fr165,price0fr166,price0fr167],[6,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,(-997780924),2933155714,62875152,1364720202,242406276,255422322,547687704,(-2998640988)]⟩,⟨[price0fr231,price0fr20,price0fr2,price0fr23,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr142,price0fr131,price0fr164,price0fr159,price0fr160,price0fr165,price0fr166,price0fr168,price0fr169],[6,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,(-997780924),2933155714,62875152,242406276,255422322,547687704,(-365173206),999546996]⟩,⟨[price0fr231,price0fr20,price0fr2,price0fr23,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr142,price0fr106,price0fr131,price0fr164,price0fr159,price0fr160,price0fr133,price0fr165,price0fr170],[6,1712612214,6662706099,1704051213,114873400,997780924,1454497656,148186710,2158950252,416900907,1633920786,(-997780924),2933155714,62875152,242406276,547687704,255422322,1364720202]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr219,price0fr177,price0fr178,price0fr179,price0fr180,price0fr14,price0fr117],[12,5997281976,125750304,27504868698,15408768152,2908995312,296373420,453282963,3864617541,858056518,9197974456,12012516028,8587291600,10329841138,(-9445348118),2796974414,510844644,484812552]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr179,price0fr181,price0fr136],[10,4997734980,425703870,104791920,6567149644,3762691494,858812564,5954079368,2424162760,246977850,2960196087,638054333,2436687288,4221698334,3712795954,(-6149483242),609171822,404010460]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr179,price0fr182,price0fr14,price0fr127,price0fr183],[10,4997734980,6567149644,3762691494,858812564,5954079368,2424162760,246977850,2960196087,638054333,2436687288,4221698334,3712795954,(-6149483242),609171822,425703870,104791920,404010460]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr8,price0fr111,price0fr16,price0fr219,price0fr177,price0fr179,price0fr233,price0fr15,price0fr129,price0fr234],[6,2998640988,255422322,18917354918,7704384076,1454497656,148186710,2158950252,11630144166,5593948828,14928828366,6006258014,4293645800,(-9887594628),1398487207,62875152,242406276,10329841138]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr20,price0fr2,price0fr3,price0fr13,price0fr6,price0fr7,price0fr184,price0fr143,price0fr185,price0fr15,price0fr129,price0fr235,price0fr56,price0fr78,price0fr236],[2,999546996,85140774,570870738,3428472554,294302508,484832552,49395570,719650084,997780924,3611015478,(-249445231),20958384,80802092,3712795954,3285811708,1717234106,997780924]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr20,price0fr2,price0fr3,price0fr13,price0fr6,price0fr7,price0fr16,price0fr184,price0fr185,price0fr15,price0fr129,price0fr56,price0fr78,price0fr238,price0fr239],[8,3998187984,340563096,2283482952,13713890216,1177210032,1939330208,197582280,2878600336,407121904,(-3434468212),858617053,83833536,323208368,13143246832,6868936424,3434468212,7425591908]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr20,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr229,price0fr16,price0fr184,price0fr185,price0fr15,price0fr129,price0fr56,price0fr79,price0fr240],[5,2498867490,212851935,1427176845,3737743724,1120641707,1856397977,1212081380,123488925,4293085265,2110849167,(-3074741621),304585911,52395960,202005230,788937362,1799125210,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr16,price0fr219,price0fr184,price0fr185,price0fr15,price0fr129,price0fr96,price0fr204,price0fr78],[5,2498867490,212851935,5164920569,1120641707,1856397977,1212081380,123488925,1799125210,2110849167,1427176845,(-3074741621),304585911,52395960,202005230,(-638239483),(-3074741621),4293085265]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr20,price0fr2,price0fr3,price0fr13,price0fr122,price0fr123,price0fr219,price0fr188,price0fr184,price0fr189,price0fr143,price0fr190,price0fr14,price0fr117,price0fr191],[54,26987768892,565876368,19470777032,15190340016,7946167716,13090478904,254205264,11856856534,31466275558,29871961770,83410609670,11348446006,90950620270,(-18038183025),2298800898,2181656484,1079475126]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr109,price0fr3,price0fr13,price0fr32,price0fr16,price0fr196,price0fr179,price0fr202,price0fr197,price0fr14,price0fr117,price0fr37,price0fr198,price0fr250,price0fr200],[32,15992751936,335334144,38891066080,4708840128,7757320832,13737872848,11498040722,5064067875,(-8544513651),9354659631,(-3991123696),1362252384,1292833472,2223471504,15154348804,44506697291,790329120]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr3,price0fr13,price0fr32,price0fr219,price0fr184,price0fr143,price0fr190,price0fr14,price0fr117,price0fr37,price0fr192,price0fr194,price0fr214,price0fr56,price0fr251],[62,30985956876,649709904,9123377748,15029809112,26617128643,13765476184,86922821797,223924706124,(-36315689151),2639363994,2504864852,4307976039,58339934807,2858288699,54408418113,88094686764,4185314728]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr20,price0fr2,price0fr3,price0fr13,price0fr32,price0fr184,price0fr143,price0fr190,price0fr14,price0fr117,price0fr37,price0fr192,price0fr214,price0fr56,price0fr252],[2,999546996,20958384,2288104844,3428472554,294302508,484832552,858617053,498890462,2613234554,(-249445231),85140774,80802092,138966969,498890462,2216124568,3285811708,49395570]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr2,price0fr3,price0fr13,price0fr7,price0fr219,price0fr184,price0fr143,price0fr190,price0fr14,price0fr117,price0fr194,price0fr214,price0fr96,price0fr204,price0fr78],[2,999546996,20958384,7662743676,294302508,484832552,719650084,5271578092,1985692324,5586838278,(-496423081),85140774,80802092,24697785,4700707354,(-1985766384),1738714474,1717234106]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr2,price0fr3,price0fr13,price0fr32,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr254,price0fr213,price0fr56,price0fr214],[18,8995922964,188625456,13199004002,2648722572,4363492968,7727553477,8179877622,22316832216,26453236614,(-4467807729),766266966,727218828,1250702721,3663472006,222280065,37681378678,6563904354]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr20,price0fr21,price0fr3,price0fr13,price0fr32,price0fr219,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr220,price0fr221],[6,2998640988,62875152,6161224412,1452350382,882907524,1454497656,2575851159,11309785506,6161094086,15554380590,11310745726,(-2230202793),255422322,242406276,416900907,3669835218,148186710]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr3,price0fr13,price0fr122,price0fr32,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr222,price0fr117],[6,2998640988,255422322,62875152,2061422090,790299132,7618342902,882907524,1454497656,148186710,2158950252,277933938,200623166,472122270,4299461022,4988112766,1044709113,242406276]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr3,price0fr13,price0fr122,price0fr32,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr117,price0fr223],[6,2998640988,255422322,62875152,2061422090,790299132,7618342902,882907524,1454497656,148186710,2158950252,277933938,200623166,472122270,4299461022,4988112766,242406276,1044709113]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr177,price0fr179,price0fr202,price0fr224,price0fr167,price0fr225],[2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,(-905005010),406114548,(-1194103386),(-999546996),80802092]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr177,price0fr179,price0fr202,price0fr168,price0fr169,price0fr225],[2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,(-905005010),406114548,(-860921054),333182332,80802092]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr177,price0fr179,price0fr202,price0fr226,price0fr170,price0fr225],[2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,(-905005010),406114548,194556390,999546996,80802092]⟩]
private theorem price0frk10:FQ.allOk 17 price0frc10=true:=by decide +kernel
@[reducible] private noncomputable def price0frc11:List FQ.C:=[⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr126,price0fr14,price0fr127,price0fr128,price0fr129,price0fr130],[20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,853739740,289945340,3062167709,778668680,3062167709]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr126,price0fr134,price0fr135,price0fr15,price0fr136,price0fr130],[20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,3062167709,853739740,289945340,778668680,3062167709]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr126,price0fr138,price0fr135,price0fr139,price0fr140,price0fr130],[20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,3062167709,853739740,289945340,778668680,3062167709]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr8,price0fr111,price0fr9,price0fr106,price0fr153,price0fr154,price0fr155,price0fr156,price0fr157,price0fr130],[3,3715292990,2065803443,876513022,444665451,760718730,700831812,74164932,1055675361,38424706,744100442,361145269,1438257936,286631578,128060961,43491801,2284785078,116800302,405153366]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr32,price0fr111,price0fr16,price0fr219,price0fr126,price0fr14,price0fr127,price0fr128,price0fr129,price0fr130],[20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,851407740,209583840,3074741621,808020920,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr32,price0fr111,price0fr16,price0fr219,price0fr126,price0fr134,price0fr135,price0fr15,price0fr136,price0fr130],[20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,3074741621,851407740,209583840,808020920,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr32,price0fr111,price0fr16,price0fr219,price0fr126,price0fr138,price0fr135,price0fr139,price0fr140,price0fr130],[20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,3074741621,851407740,209583840,808020920,3074741621]⟩,⟨[price0fr231,price0fr20,price0fr2,price0fr23,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr111,price0fr92,price0fr106,price0fr153,price0fr154,price0fr155,price0fr156,price0fr157,price0fr130],[2,570870738,1654180770,256193724,507347076,191170339,485472847,484832552,49395570,719650084,563466292,26835230,999546996,195113507,85140774,20958384,1525720102,80802092,267703342]⟩]
private theorem price0frk11:FQ.allOk 18 price0frc11=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At128x65_0:Rules53 .a 128 ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 0 d0x0 d1x0
    ·rcases step53 k (35) with d2x0|d2x0
     ·rcases step53 p (479) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x3 d2x0 d3x0 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 1 d4x0 d5x1
      ·rcases step53 k (34) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 price0frk5 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut rb ez ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut rb ez ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 0 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 z0x2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d1x0 d1x5 ve d2x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 18 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 19 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re ut ur ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut uk hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 price0frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 3 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 9 ζ h.q.hi h.bi h.cz h.pay.pos re ut ur ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut uk hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 price0frk1 0 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 19 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 20 ζ h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 1 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 price0frk1 1 h.q.he.2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 24 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem cLocalA64At128x65_1:Rules53 .a 128 ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 11 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 12 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 0 d0x0 d1x0
    ·rcases step53 k (35) with d2x0|d2x0
     ·rcases step53 p (479) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 27 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x3 d2x0 d3x0 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 28 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 1 d4x0 d5x1
      ·rcases step53 k (34) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 price0frk5 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut rb ez ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut rb ez ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 31 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 z0x2 d0x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 2 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 5 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos uk ez z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 18 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos um ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 20 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d1x1 d2x0 d2x5 ve
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 6 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 7 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 8 ζ h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 3 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 7 ζ h.q.he.1 h.q.hi h.q.hr h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av uk cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 6 ζ h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 3 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 7 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 8 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 9 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur cm hk rv xmu y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 10 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 k (83) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 10 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases step53 p (373) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 price0frk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 19 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (399) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 20 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 21 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 22 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 3 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 23 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 27 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 29 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At128x65

section UnitLocalA64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At2048x65_0 {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,hmin,ez,ezr,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,hmin,ezr,erz,z0x0,z0x1,d0x2,d0x3]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d1x0]
    ·linarith only[d0x0,d1x0]
    ·rcases step53 k (579) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x3,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d1x0,d2x0,d3x0]
      ·rcases step53 k (584) with d4x0|d4x0
       ·rcases step53 p (8209) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,z0x0,z0x1,d0x3,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d0x3,d3x0,d4x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (129) with d6x0|d6x0
         ·rcases step53 k (583) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d3x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d4x0,d6x0]
       ·rcases splitMultiple53 hwke (by decide) (258) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x3,d1x0,d4x0,d5x0]
        ·rcases splitMultiple53 h4 (by decide) (129) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,z0x0,z0x1,d0x3,d1x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (588) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d6x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (130) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d1x0,d7x0,d8x0]
           ·rcases step53 k (593) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d8x0,d9x0]
            ·rcases splitMultiple53 hwke (by decide) (262) with d10x0|d10x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x3,d1x0,d9x0,d10x0]
             ·rcases splitMultiple53 h4 (by decide) (131) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,z0x0,z0x1,d0x3,d1x0,d9x0,d10x0,d11x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d1x0,d11x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,rb,hmin,ez,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,rb,hmin,ezr,erz,z0x0,z0x1]
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,hmin,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d0x0,d1x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,hmin,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x1,d5x0,d6x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,ez,z0x0,z0x1,z0x2,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,hmin,ez,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d3x2,d4x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,hmin,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d1x0,d1x1,d2x0,d2x5,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uk,hmin,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,hmin,hs,g0x0,wax0,wax1,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hmin,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,cm,hmin,hk,hs,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[hmin,g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hmin,hk,hs,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,cm,hmin,hk,xmu,y,d1x0,d1x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,cm,hmin,hs,xmu,y,d1x0,d1x1,d2x0,d4x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,hmin,hk,xmu,y,d1x0,d1x1,d2x0,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hmin,hk,rv,xmu,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (1365) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (427) with d3x0|d3x0
       ·linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d2x0,d3x0]
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0]
        ·rcases splitMultiple53 hwke (by decide) (2226) with d5x0|d5x0
         ·rcases splitMultiple53 htri (by decide) (-1) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.q.ha,lm,d0x1,d1x0,d6x0]
          ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·rcases splitMultiple53 h.hd (by decide) (128) with d7x0|d7x0
           ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d7x0]
           ·rcases splitMultiple53 hgap (by decide) (344) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d7x0,d8x0]
            ·rcases splitMultiple53 hkpe (by decide) (431) with d9x0|d9x0
             ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d6x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgap (by decide) (345) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d9x0,d10x0]
              ·rcases splitMultiple53 hwke (by decide) (2246) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,d6x0,d10x0,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (129) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,d10x0,d11x0,d12x0]
                ·rcases step53 k (1733) with d13x0|d13x0
                 ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hwke (by decide) (2253) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x3,d1x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h4 (by decide) (780) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d13x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hkpe (by decide) (434) with d16x0|d16x0
                    ·linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d15x0,d16x0]
                    ·rcases splitGap53 h.q.hp (by decide) (694) with d17x0|d17x0
                     ·linarith only[h.q.he.2,hg,high.eq,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hwke (by decide) (2259) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hkpe (by decide) (435) with d19x0|d19x0
                       ·linarith only[h.q.hi,h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hgap (by decide) (348) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d19x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (436) with d21x0|d21x0
                         ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d6x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hgap (by decide) (349) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d6x0,d22x0]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d6x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At2048x65
