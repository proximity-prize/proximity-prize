import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x92h128:Rules53 .p 128 ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ezr,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,un,ez,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,un,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,re,ut,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0,d1x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,un,ez,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,un,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0,d2x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,ut,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-3) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ez,kwz,z0x1,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,z0x1,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,uv,uk,ez,z0x0,z0x1,d0x0,d2x0,d3x0]
     ·rcases step53 k (-1) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.cz,h.pay.pole.1,ut,ez,z0x1,d0x0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,ie,gr,her,z0x1,z0x2]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,un,ut,ef,her,hw,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,gr,z0x0,z0x1,z0x2,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,gr,z0x0,z0x1,z0x2,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,gr,z0x0,z0x1,z0x2,d1x0,d1x1]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,z0x2,d0x0,d0x5,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,z0x2,d0x0,d0x1,d0x5,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,cm,ef,gr,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases step53 w (1) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (-1) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d0x0,d2x0]
      ·linarith only[h.q.hc,h.bi,h.so,h.cz,re,un,ut,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·have vr:=hv d1x0
      linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,d1x0,d1x5,vr]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ie,hk,g0x0,wax0,wax1,wax2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hk,hL,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,ie,hk,lmu,xmu,g0x0,y,d0x0]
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
   ·rcases splitGap53 h.q.hp (by decide) (63) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·rcases step53 r (102) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,wax2,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d4x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ie,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x0,d4x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d1x0,d3x0]
      ·rcases step53 r (257) with d4x0|d4x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,g0x0,d2x2,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,um,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·linarith only[h.q.hi,h.cz,h.pay.pole.1,ut,lm,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.bi,d1x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,ie,lm,la,high.eq,g0x1,y]
