import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.PEMoveP48

set_option Elab.async false
section Batch68PointF1665
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointF1665:Rules53 .f 16 ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,re,ut,ezr,erz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ur,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,tf,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kwz,y0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,ez,y0,d0x0,d1x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ay,y0,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,kwz,y0,d0x0,d2x0,d5x0,ve]
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kwz,y0,d0x0,d1x0,d2x0,d5x0,d6x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          linarith only[ya,d4x0,d6x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,tf,y0,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ez,tf,y0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ez,tf,y0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ez,tf,y0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ez,tf,y0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ez,tf,y0,d2x0,d3x1,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,uv,uk,y0,d0x0,d1x0,d2x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,ut,av,yn,ya,cm,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,cm,ie,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,re,ut,uk,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,re,ut,av,cm,hk,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,ut,ue,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,um,ut,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hi,h.q.hr,h.bi,h.so,h.cz,re,ut,ur,hk,y,d1x0,d1x1,d2x0,d3x0,d3x1]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x5,vr,d3x0,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,ut,ue,cm,hk,rv,lmu,y,d0x0,d1x1]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.so,h.cz,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.so,h.cz,ut,av,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,av,hg,la,high.eq,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (10) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,um,hg,high.eq,wax0,wax2,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end Batch68PointF1665

section Batch68PointP1665
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointP1665:Rules53 .p 16 ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,un,ut,yn,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,re,un,ut,yn,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,un,ut,yn,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ay,ez,az,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,un,ut,yn,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,ez,kwz,z0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,z0x1,z0x2]
  ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,yn,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,h.cz,re,un,ut,yn,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,yn,cm,hk,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,yn,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,wax0,wax1,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases step53 k (10) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,yn,ay,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1,d2x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,yn,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,un,yn,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases step53 r (10) with d4x0|d4x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax0,wax1,d0x0,d1x2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax1,eq7,d0x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d1x1,d2x0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax1,eq7,d0x0,d2x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d1x3,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d4x0]
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d1x3,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d4x0]
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ay,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,yn,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,lm,la,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,yn,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end Batch68PointP1665

section Batch68HeightBill65
set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointA1665:Rules53 .a 16 ⟨488259969,244130124,-229167493,100000200,89395055,-54735020,-29262109,0,36387816,50,0,30066463,-83726257,18102465,7629055,2651324,3017074⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,ut,ur,erz,kwz,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,ut,ur,erz,kwz,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,ut,ur,erz,hz.hw,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,kz,kwz,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,ut,uk,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,cm,hg,ie,z0x0,z0x2,d0x0]
   ·rcases step53 w (14) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x2,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,cm,z0x1,z0x2,d0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,ie,her,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,re,ut,uk,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,cm,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,ut,ue,hk,rv,lmu,xmu,g0x0,y,d0x0,d1x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,um,ut,hk,lmu,xmu,y,d0x0,d1x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hi,h.q.hr,h.bi,h.so,h.cz,re,ut,ur,hk,xmu,y,d1x0,d1x1,d2x0,d3x0,d3x1]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,xmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,xmu,y,d1x0,d1x1,d2x0,d2x5,vr,d3x0,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,ut,ue,cm,hk,rv,lmu,xmu,y,d0x0,d1x1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (10) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,um,hg,high.eq,wax0,wax1,wax2,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
/- The second valuation is summed on the same sites as the first.
   Its coefficients of the three degrees discarded below are nonpositive. -/
theorem ledgerF65_of (h:Witness53 .f 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    ledgerF65 R z K U y low b v:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,pointF1665⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold ledgerF65
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
theorem ledgerA65_of (h:Witness53 .a 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    ledgerA65 R z K U y low b v:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨488259969,244130124,-229167493,100000200,89395055,-54735020,-29262109,0,36387816,50,0,30066463,-83726257,18102465,7629055,2651324,3017074⟩ ⟨by decide,by decide,by decide,pointA1665⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold ledgerA65
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
theorem ledgerP65_of (h:Witness53 .p 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    ledgerP65 R z K U y low b v a:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,pointP1665⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold ledgerP65
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end Batch68HeightBill65

section Batch68Special53
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39
theorem Point39.validG4816Score62:Valid45 16 gSpec45 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Zero45 at cost
  clear hsp
  have zlo:16≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:1043499360*(K-r+w)≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   linarith
  have neg: -1483606285*(K-r+w)-859292725≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   by_cases vv:v=1
   ·have:=hv3 vv
    linarith
   by_cases ii:i=1
   ·have:=src ii
    linarith
   have ii0:=show i=0 by omega
   have vv0:=show v=0 by omega
   linarith
  rcases cost with h|h|h|h|h
  all_goals linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  clear hstep
  unfold Point39.Far45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  rcases hY with hY|hY|hY|hY|hY<;>rcases hcase with h|h
  ·first | linarith | omega
  ·first | linarith | omega
  ·first | linarith | omega
  ·have hR:11*H+6*v-6*i+2*b+8*v≤10*r:=by linarith
   have hW:6*w≤4*r+H+6*i-2*b-8*v:=by linarith
   have hvv:v+i≤ e:=by
    clear * - src sv hi he hv
    by_cases vv:v=1
    ·have:=sv vv;omega
    by_cases ii:i=1
    ·have:=src ii;omega
    omega
   first | linarith | (by_cases ee:e=1<;>by_cases ii:i=1<;>by_cases vv:v=1<;>omega)
  ·first | linarith | omega
  ·rcases parity with pa|pa|pa<;>first | linarith | omega
  all_goals first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  have hf:0≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    by_cases vv:v=1
    ·have nop:i=0∧b=0:=by omega
     by_cases sm3:r=3
     ·have wd:w≤0:=by omega
      linarith
     have ge5:5≤ r:=by omega
     linarith
    have vv0:v=0:=by omega
    linarith
   have even:e=0:=by omega
   first | linarith | omega
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·have wr:3*w≤2*r+3*i-4*v-b:=by linarith
    have ve:i+v≤ e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H≤2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e≤2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear * - hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,gSpec45] at hmt ht
  have rlo:16≤ H:=by clear * - range;omega
  have rhi:H≤16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤504636*s+474588*a+3702*H-499800*e+247584*v+2354892*i-1436784*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-623592*a+504636*y+15432*H-299880*e-1062576*v+2321280*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   ·omega
   all_goals
    rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
  unfold y at cutW
  have cutY:0≤-12060*a+33066*y+5094*H-49980*e-54600*v+295008*i-163518*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤504636*s+474588*a-55374*H-499800*e+247584*v+2354892*i-1436784*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWM1
    clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
     have cutWM1:0≤-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWM1
     clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u h7
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u vm
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2900000
set_option maxRecDepth 5100
variable {K r w e v i a H G c L xT u ρ:ℤ}
theorem poleFacts51 (p:Point6435 K r w e v i a H G c L xT) (d:Reserve51 K r w a v i u ρ) :
  0≤u∧u≤1∧u+v≤1∧3*u≤a∧u≤K+i∧2*u≤r+i ∧
  v+3*u≤a∧e+u≤r+i:=by
 obtain ⟨_,_,_,_,he,hi,hv,hr,ha,hK,_,hv1,_,hp⟩:=p
 have va:v≤a:=by
  by_cases h:v=1
  ·have:=hv1 h;omega
  omega
 rcases d.pole with h|h<;>omega
theorem poleZero51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
  (src:i=1 → e=0) (hv3:v=1 → e=0∧2≤r∧w≤0∧(w<0 → 1-w≤ K)) :
  e+i≤1∧e+2*u+2*v≤r:=by
 obtain ⟨_,_,_,_,he,hi,hv,hr,_,_,_,_,_,hp⟩:=p
 have ui:e+i≤1:=by
  by_cases h:i=1
  ·have:=src h;omega
  omega
 by_cases h:v=1
 ·have:=hv3 h
  rcases d.pole with h|h<;>omega
 rcases d.pole with q|q<;>omega
theorem polePositive51 (d:Reserve51 K r w a v i u ρ) (hr:2≤r):
  5*(8*K-4*w-34-31*i)-40*r+66≤3*ρ:=by
 by_cases h:0<8*K-4*w-34-31*i
 ·exact d.large h
 have:=d.pos
 omega
theorem poleHeight51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
  (hw:w≤r+i) (tq:4*(K-r+w)=H) (high:64≤H) :
  10*H-60*w-104-155*i≤3*ρ:=by
 have:=p.hv
 by_cases h:0<8*K-4*w-34-31*i
 ·have:=d.large h;omega
 have:=d.pos
 omega
theorem poleLow51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
  (hw:w≤r+i) (vrw:e+2*v-i≤r-w) (ui:e+i≤1) (tq:4*(K-r+w)=H) (hh:H=32) :
  72-72*i≤ρ+20*w∧72-72*i+20*e≤ρ+20*r:=by
 have:=p.hv
 have:=p.hi
 have:=p.he
 have:=p.hr
 have:=d.pos
 by_cases h:0<8*K-4*w-34-31*i
 ·have:=d.large h;omega
 omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39
section
theorem Point39.validSphere51row2:Valid51 32 gSpec45 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,hs,bi,rp,vre,vrw,tq,tl,tx,ty,ue]
  ·obtain ⟨rf1,rf2⟩:=poleLow51 qn50 pd hw vrw ui tq hh
   linarith only[hh,hc,hL,hX,hi,hv0,bi,hw,vre,vrw,tq,ty,ue,rf1]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,he1a,hi,hK,bi,rp,rf,uu,uv,hG,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,tq,ty,hcase]
  ·have aux0:0≤K-2*v+i-15:=by clear * - hcase hh hv1a va hG tq so b0;first | omega | lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rp,hG,va,tq,ty,hcase,va0,aux0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,hv1a,b0,so,rp,uu,re,rh,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,vre,hML,hMX,hg,ty,hcase,ku,va0]
   ·linarith only[hh,hc,hi,hv0,hs,bi,rp,hkw,vre,hg,tl,tx,ty,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,va0]
   ·have aux0:0≤K-3*v+i-u-18:=by clear * - ua hp hwr src hv1a hv0 hv1 so uv iv hg b0 tq um hh he1a hi;first | omega | lia
    linarith only[hh,hc,hL,hX,he1a,hi,hv0,ha,bi,rp,uu,hwr,hg,tq,ty,aux0]
   ·linarith only[hh,hc,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·have aux0:0≤K-4*v+i-u-21:=by clear * - uv hv1 sv hh hg iv hi hv1a so ua tq hp hwr b0 he1a;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-24:=by clear * - uv ua so hg hp tq b0 hv1 ha iv hwr hv1a hv0 hi he1a src um he0 hh;first | omega | lia
    linarith only[hh,hc,hL,he1a,hi,hv0,bi,rp,uu,hg,tq,ty,tx,aux0,aux1]
   ·have aux0:0≤K-2*v+i-27:=by clear * - hh hg hwr h2r hy3 iv he1a hi tq hv1;first | omega | lia
    have aux1:0≤K+r-e-2*v+3*i-49:=by clear * - ha h2r hp hy3 hwr tq hg hv0 hi he1a he0 hh;first | omega | lia
    have aux5:0≤2*w-2*e-20*v+10*i+ρ-92:=by clear * - h5 hv1 tq iv h2r hwr hg ha hv1a hy3 hi rf rp he1a he0 hh;first | omega | lia
    linarith only[hh,hc,hX,he1a,hi,hv0,bi,hy3,hg,tq,ty,tl,va0,aux0,aux1,aux5]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-2*v+i-35:=by clear * - hv1 h2r hwr he1a hh hi hy3 iv hg tq;first | omega | lia
     have aux1:0≤r-e+2*i-22:=by clear * - h2r ha hg hwr hp hv0 hi he1a hh hy hy3;first | omega | lia
     linarith only[hh,hc,hL,hX,he1a,hv0,bi,rf,hy,hy3,hg,tq,ty,va0,aux0,aux1]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·have aux0:0≤K-3*v+i-46:=by clear * - uv hp hv1a h2r limit va iv hg hy3 hh hv1 uu he1a hwr hi;first | omega | lia
    have aux1:0≤K+r+e-5*v+i-2*u-90:=by clear * - bi um b0 h5 hv1 hg ha h2r hp ua hv1a hy3 hv0 hwr iv src hi he1a limit he0 uu hh uv hy;first | omega | lia
    have aux2:0≤r-w-3*v+i+42:=by clear * - h5 hp hv1 h2r va hy3 iv ha hv1a hi he1a hwr hg hh;first | omega | lia
    linarith only[hh,hL,hX,he1a,hi,hv0,bi,rp,uu,hg,cg,ty,aux0,aux1,aux2]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,b0,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
section
theorem Point39.validSphere51row4:Valid51 64 gSpec45 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:179-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,hv0,bi,ur,hw,vre,vrw,tq,ty,ue,rf1]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,rp,rf,uv,hG,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,tq,ty,hcase]
  ·have aux0:0≤r+e-2*v-2*u-72:=by clear * - uv hG he1a ua va hcase src hp so iv tq hv0 ha he0 hh hi hv1a b0 um;first | omega | lia
   have aux1:0≤r+e-G-2*v-2*u-8:=by clear * - tq hG um so b0 hv1 iv ha uv ua hp hv1a hv0 hi he1a src he0 hstep hcase hh;first | omega | lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,tq,ty,aux0,aux1]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uu,hG,re,rh,iv,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,hw,va,rh,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,hcase,ku,ue,va0]
   ·linarith only[hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
   ·have aux0:0≤K+r-2*e-v+4*i-3*u-93:=by clear * - hi ua hv0 b0 hwr ext va ha hp tq he1a um so hh hg uu;first | omega | lia
    linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,so,rp,uu,hwr,ext,hg,tq,ty,aux0]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·have aux0:0≤K-3*v+i-u-42:=by clear * - hh hi tq hg um hv0 hv1 ua iv uv so hp hv1a he1a src b0 hwr;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-46:=by clear * - hg iv so b0 hp ext ha tq hv0 hi he1a hwr he0 va hh uv um ua;first | omega | lia
    linarith only[hh,hc,hL,he1a,hi,hv0,b0,rp,hwr,ext,hg,tq,ty,tx,aux0,aux1]
   ·have aux0:0≤K-3*v+i-54:=by clear * - hi iv hv1 tq va hy3 hg h2r hwr hh he1a;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-44:=by clear * - ru hy3 ha hwr iv um hv0 ua hi he1a uv h2r he0 va hg hh hp;first | omega | lia
    linarith only[hh,hc,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,tl,aux0,aux1]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-3*v+i-70:=by clear * - he1a hv1 hh va hwr hy3 h2r hg iv tq hi;first | omega | lia
     have aux1:0≤r+e-2*v-2*u-44:=by clear * - ru hy3 um ha uv hp ua hv0 hi hwr h2r iv va he1a he0 hg hh;first | omega | lia
     linarith only[hh,hc,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,aux0,aux1]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·have aux1:0≤K+r-e-2*v+4*i-b-177:=by clear * - h2r hy3 ha hwr hp bi hv0 limit hi h5 he1a he0 hh hg iv;first | omega | lia
    have aux2:0≤K+r+e-4*v+2*i-b-2*u-177:=by clear * - hwr hp h2r uv bi hy3 hy um hg ha iv h5 hv0 hi he0 ua limit hh;first | omega | lia
    have aux3:0≤r-w-2*v+2*i-b+85:=by clear * - hwr hv1 h5 bi hg iv hv1a h2r hi hh;first | omega | lia
    have aux5:0≤2*r-2*e-24*v+10*i+ρ-178:=by clear * - limit bi h5 b0 h2r ha hwr uv uu hv1a hv1 hg he1a rf he0 hy3 rp hh;first | omega | lia
    linarith only[hh,hL,hX,he1a,hv0,rp,hwr,hy3,hg,cg,ty,limit,aux1,aux2,aux3,aux5]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
section
theorem Point39.validSphere51row6:Valid51 128 gSpec45 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:392-51*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,hi,hv0,hr,bi,vre,vrw,tq,ty,ue,rf1]
  ·linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,so,rp,uv,hG,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,tq,ty,hcase]
  ·have aux0:0≤K-2*v+i-u-58:=by clear * - hv1a um hG b0 hp hh iv ua hv0 uv hcase tq he1a so;first | omega | lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rp,uu,hG,va,tq,ty,hcase,aux0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rp,uu,hG,re,rh,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,hw,va,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,hcase,ku,ue,va0]
   ·linarith only[hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
   ·have aux0:0≤K-2*v+i-71:=by clear * - tq he1a hh iv hwr so ext b0 hg;first | omega | lia
    have aux1:0≤r-e+2*i-116:=by clear * - hwr ha hp tq hv0 hi b0 uu he1a ext ua hg hh so;first | omega | lia
    linarith only[hh,hc,hL,hX,he1a,hv0,bi,so,rp,hwr,hg,tq,ty,va0,aux0,aux1]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·have aux0:0≤K-e-v+2*i-u-83:=by clear * - hp ua hh um b0 hg tq hv0 he1a hwr so hi;first | omega | lia
    have aux1:0≤r-e+2*i-2*u-90:=by clear * - b0 hwr so ha hp hg hv0 tq hi he1a um hh ua;first | omega | lia
    linarith only[hh,hc,hL,he1a,hv0,rp,uu,hwr,ext,iv,hg,tq,ty,tx,aux0,aux1]
   ·have aux0:0≤K-2*v+i-107:=by clear * - tq iv he1a hi hwr hh hg h2r hv1 hy3;first | omega | lia
    linarith only[hh,hc,hX,he1a,hv1a,ha,bi,rf,ua,hwr,hy3,hg,tq,ty,tl,aux0]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-2*v+i-139:=by clear * - iv he1a h2r tq hv1 hh hy3 hwr hg hi;first | omega | lia
     linarith only[hh,hc,hL,hX,he1a,ha,bi,rf,ua,hwr,hy3,iv,hg,tq,ty,aux0]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·have aux1:0≤r+e-2*v-2*u-172:=by clear * - iv ru uv hwr h2r h5 va ha um hp hy3 hg ua hv0 hi he1a he0 hh;first | omega | lia
    have aux2:0≤r-w-3*v+i+170:=by clear * - hv1 h2r h5 hy3 hv1a hwr hi hp hg he1a iv hh;first | omega | lia
    linarith only[hh,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,cg,ty,limit,aux1,aux2]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39
section
theorem Point39.validPE49P16BigR0:ValidP45 16 pSpec45 ⟨10603,14130,5188,9480,7667,3272,1012,0,0,0,29516,64746,32357,0,182⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.ZeroP45 at cost
  clear hsp
  have zlo:16≤H:=by clear * - range;omega
  have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i≤K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:10603*(K-r+w)≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
   linarith
  have neg: -14130*(K-r+w)-7667≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -14130*(K-r+w)≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v≤K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h
  ·linarith
  ·linarith
  ·rcases h with ⟨eq|le,hy⟩
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.FarP45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    first | linarith | omega
  rcases hcase with h|h
  ·first | linarith | omega
  ·rcases parity with pa|pa|pa<;>first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,pSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  have hf:0≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
   have hpe2:e+2*v≤r∧e+2*v-i≤r-w:=by
    clear * - he hr hs3 hp hv3 hi hv
    by_cases vv:v=1
    ·have u:=hv3.2 vv
     omega
    omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·have wr:3*w≤2*r+3*i-4*v-b:=by linarith
    have ve:i+v≤ e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H≤2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e≤2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear * - hl hp rh he hi
     omega
    have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
      (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
     clear * - he hi hv ve b0 bi
     omega
    rcases comb with c1|c1|c1|c1|c1
    ·have uv:8≤ r∧w+8≤ r+5:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:9≤ r∧w+9≤ r+6:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:7≤ r∧w+7≤ r+5:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:7≤ r∧w+7≤ r+5:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
    ·have uv:9≤ r∧w+9≤ r+4:=by
      clear * - ev wr c1 lo hiH
      omega
     linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,pSpec45] at hmt ht
  have rlo:16≤ H:=by clear * - range;omega
  have rhi:H≤16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤486288*s+511404*a+95772*H-460020*e+174192*v+2425896*i-1455132*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-568476*a+486288*y+66933*H-276012*e-1062576*v+2330856*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤681*a+28033*y+68096*H-46002*e-49860*v+293049*i-162333*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM3:0≤486288*s+511404*a-969*H-460020*e+174192*v+2425896*i-1455132*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤486288*s+511404*a-59967*H-460020*e+174192*v+2425896*i-1455132*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-568476*a+486288*y-11718*H-276012*e-1062576*v+2330856*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold y at cutWM1
    linarith
   ·rcases h7 h u.1 with h7|h7
    ·linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem beginG53 (t:Window)
  (db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (range:t.bound H)
  (minY:4*zDen+2*H≤ degY)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt)):
  (H=16 ∧ Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree) ∨
  (32≤H∧Guard53 (min H 2048) db dt back δ degR zDen degK degU degY nLow nOne nThree):=by
 by_cases hh:H=16
 ·left
  refine ⟨hh,?_⟩
  have paid0:=all 16 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4816Score62.fee49
  simp only[Weight.score] at paid0
  have level:16≤ H:=by clear * - hh;omega
  have b0:4*zDen+32≤ degY:=by linarith only[minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  ·rw[max_eq_left cut] at hs41
   have q0:3130403323155584+2085270080*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne≤2086998720*(degK-4*db-2*dt)+5934425140*(degU-db-dt)+2911212888*(degR-db)+25792000000*nLow:=by
    linarith only[hk,hc,hl,hi,paid0,hs41,level]
   exact ⟨by exact_mod_cast b0,.inl ⟨by exact_mod_cast cut,by exact_mod_cast q0⟩⟩
  ·rw[max_eq_right cut] at hs41
   have q0:3130403323155584-1735708000*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne≤3042243240*(degK-4*db-2*dt)+4023936100*(degU-db-dt)+1000723848*(degR-db)+25792000000*nLow:=by
    linarith only[hk,hc,hl,hi,paid0,hs41,level]
   exact ⟨by exact_mod_cast b0,.inr ⟨by exact_mod_cast cut,by exact_mod_cast q0⟩⟩
 have h32:32≤ H:=by
  clear * - range hh
  cases t<;>simp only[Window.bound] at range<;>omega
 right
 refine ⟨h32,?_,?_,?_⟩
 ·intro hp
  have hh:H=32:=by clear * - hp;omega
  have paidS:=guard 32 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row2
  simp only[Weight.score] at paidS
  have level:32≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:967160957345536-1221866144*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
 ·intro hp
  have hh:H=64:=by clear * - hp;omega
  have paidS:=guard 64 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row4
  simp only[Weight.score] at paidS
  have level:64≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
 ·intro hp
  have hh:H=128:=by clear * - hp;omega
  have paidS:=guard 128 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row6
  simp only[Weight.score] at paidS
  have level:128≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
theorem beginP53 (t:Window)
  (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)
  (db dt back:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hi:low≤nLow)
  (hs41:4*S≤24*(8*zDen+(degY-4*zDen))+8*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (range:t.bound H)
  (minY:4*zDen+2*H≤ degY)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
   ValidP50 t' pSpec45 P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (credit65:H=16→ledgerF65 degR zDen degK degU degY nLow nOne nThree):
  H=16 ∨ 32≤H:=by
 have lo:16≤H:=by
  clear * - range
  cases t<;>simp only[Window.bound] at range<;>omega
 by_cases eq:H=16
 ·exact Or.inl eq
 right
 clear * - range eq
 cases t<;>simp only[Window.bound] at range<;>omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end Batch68Special53

section Batch68PackOfJEApply45
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] refund49 rebate49 Ndom
theorem native_terminal_wall1_window_global_P45
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:Point39.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512 → ((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ))
  (first45:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root)
  (second45:¬ FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Point39.Witness53 .f 16 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) ∨
  Point39.Extra53 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=hasseR JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => hdr (by
  rw[hz,← map_zero (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz => hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=ratModel_root_relations root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have hHpos:0<H:=by unfold H; positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[← Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg]; exact hHpos.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.locator_height_le_6422 B bn width j J e gPow dPow
  obtain ⟨low,high,ld,_,split⟩:=native_locator_exact_split j hj
  have deg:=A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0≤Y41:=by clear * - minY Y41;unfold Y41;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) ≤
   8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)≤_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (second_ratio_hasseD_cap41 A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have hdeg39:eL.natDegree≤JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.second_G_degree B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,jet,jetNZ,jetCap0,jetLocal,sel,W,Wn,capW,atW,R2,R2nz,cap20,at2⟩ :=
  FifthJet.Trial.native_certificate41 JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   Y41 hHpos denL Y41n capsL hdeg39
 obtain ⟨Wg,Wgn,capG,atG⟩ :=
  (FifthJet.Trial.native_certificateC47 JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   Y41 hHpos denL Y41n capsL hdeg39 first45 second45)
 have jetCap:H*spatialDegree jet≤FifthJet.Price mode (B.den.natDegree:ℤ)
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear * - mode Y41
  unfold Y41
  cases mode<;>simp only[FifthJet.Price]<;>omega
 have cap2:4*H*spatialDegree R2≤3*(8*(B.den.natDegree:ℤ)+
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear * - Y41
  unfold Y41
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((terminalSupport dp ∪ (terminalSupport (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ terminalSupport dc) ∪ terminalSupport ds) ∪ (terminalSupport Wg ∪ terminalSupport R2)) ∪ ((terminalSupport W ∪ terminalSupport zV) ∪ (terminalSupport gV ∪ terminalSupport rV))) ∪ (((terminalSupport kV ∪ terminalSupport dV) ∪ (terminalSupport yV ∪ terminalSupport log)) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ (alphaThreeSites D ∪ (terminalSupport jet ∪ orderOneSites D)))))
 have hsub_ds:terminalSupport ds ⊆ sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:spatialDegree ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[spatialDegree_extend _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:terminalSupport dp ⊆ sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:spatialDegree dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[spatialDegree_extend _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:terminalSupport dc ⊆ sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:spatialDegree dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[spatialDegree_extend _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wg:terminalSupport Wg ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2:terminalSupport R2 ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:terminalSupport W ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:terminalSupport zV ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:terminalSupport gV ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:terminalSupport rV ⊆ sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:terminalSupport kV ⊆ sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:terminalSupport dV ⊆ sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:terminalSupport yV ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:terminalSupport log ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:terminalSupport Rexpr ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:terminalSupport root ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:alphaThreeSites D ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:terminalSupport jet ⊆ sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:orderOneSites D ⊆ sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[extended_polynomial_order]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[terminal_sum_degree (ext lead) sites sa,spatialDegree_extend jK lead (nzK _ D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈sites,
   (∀(p':ℤ) (d':Point39.Line53),Point39.Level53 p' H → Point39.Eligible53 .f p' d' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)) ∧
   (∀ (t':ℤ) (P':Point39.Weight) (Q':ℤ),0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → Point39.ValidP50 t' Point39.pSpec45 P' Q' → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(refund49 D cut pole x:ℤ)):=by
  intro x _
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=terminal_power_order j J Jn x
  have hpowE:=terminal_power_order j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:terminalDerivativeCharge j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=hasse_log_local_bounds x hPn hQn hcopPQ hWn
  have hΛ_lo : -H≤H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1; nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0 → 0≤H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only[h2,hHpos]
  have hh_lo : -2≤ord x Rexpr - |ord x root|:=by
   rw[hord_root x]; exact hasse_h_always x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0 → 4∣ord x root →
    0≤ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0 → ord x root = -1 →
    -1≤ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at hb ⊢
   exact hasse_h_simple_pole x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root → -1≤ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H → 0<ord x root →
    ord x root % 4=1 → 0≤ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact hasse_h_simple_J_mod1 x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator → 0≤ord x jet:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have gloc:FifthJet.Trial.TableC47 ((data.pointNumbers x m).secondNumerator/H)
    ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   rw[hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact atG x
  have lowg:min 0 (ord x root)≤ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero hr1
   rw[FifthJet.Trial.one_zero] at hv
   exact hv
  have wloc:FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (atW x).1
  have strongPole:sel=.psi → (data.pointNumbers x m).secondNumerator/H=0 →
    0<(data.pointNumbers x m).secondDenominator → min 0 (ord x root)≤ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine (atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact at2 hm hk x
  have hnearAll:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x log∧ν-2≤ord x Rexpr - |ord x root| ∧
     (4≤ν → 3≤ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) ∧
     FifthJet.Trial.TableC47 ((data.pointNumbers x m).secondNumerator/H)
       ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg) ∧
     (mode≠.z → sel=.skip → FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨hb0,hνpos,hHν⟩ :=
    wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=hasse_log_near_even x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
   ·rw[rootPlus hr1 x hb0] at jloc wloc gloc
    refine ⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus hr1 x hb0] at h
    exact h
  have hnear:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x log∧ν-2≤ord x Rexpr - |ord x root| ∧
     (4≤ν → 3≤ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=hnearAll a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=one_le_allowance_6436 (D:=D) x
  have one0:0≤orderOneCredit D x:=by unfold orderOneCredit; split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp → (data.pointNumbers x m).secondDenominator=0 :=
   fun h => (tnsp h).elim
  constructor
  ·intro p' d' lev eligible
   have valid:=eligible.2.2.2
   have ne:(.f:Point39.Mode53)≠.even:=by decide
   rw[ite_eq_right ne] at valid
   have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
   have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
   obtain ⟨hH,h16,_,_⟩:=H_properties j level
   have value:= (moved x m kind atSite pr).local53 (m:=.f) (S:=ord x Wg) pr
    one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
    hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
    (Point39.condenseP45 gloc lowg) (fun _ => hh_pole) (fun _ => AlphaTerminalLog6430.negative_pole48 data x m pr)
    (by
     intro h1 h2 h3
     obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
     exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
    lev valid
   unfold Point39.Line53.atSite at value
   exact value
  intro t' P' Q' qp rg sp vz val plus
  have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
   intro h
   exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
  refine (moved x m kind atSite pr).old.applyP48 pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
   (ord x jet) (ord x Wg) P' vz Q' qp val plus (fun eq => zero_site47 (eq ▸ atSite)) rg one0 one hs zv (AlphaTerminalLog6430.negative_pole48 data x m pr) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
   hh_lo hh_unit hh_4 hh_mod1 (Point39.condenseP45 gloc lowg) ?_ (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
   (data.paypointBoost51 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  intro h1 h2 h3
  obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
  exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
 have hone_sum:=sum_one_credit D sites hsub_one
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 have hc_cap:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 have hR_cap:=native_hasseR_global_divisor_cap A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log ≤ -1:=terminal_log_degree rn hdr
 have hlog_le0:H*spatialDegree log ≤ -H:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) ≤
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[spatialDegree_extend _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hroot_sum :
   H*spatialDegree root=4*((B.den.natDegree:ℤ)+spatialDegree kV -
    (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=exists_terminalSiteAt D cap x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
   terminal_sum_degree root sites hsub_root,terminal_sum_degree zV sites hsub_z,hdZ,
   terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
   terminal_sum_degree gV sites hsub_g,terminal_sum_degree yV sites hsub_y,
   terminal_sum_degree rV sites hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(spatialDegree root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*spatialDegree (nativeDeterminantValue p q r)-4*U-4*spatialDegree R:=by
  unfold U
  unfold kV dV yV gV rV at hroot_sum
  linarith only[hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at capG
 rw[mul_assoc] at capG
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=B6444Jet.caps46 A B j J e Jn en gPow dPow num43 sites
 have min43:4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 obtain ⟨mn,dz,dy,dc'⟩:=sourceParts53 A B bn width j J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num43 sites
 have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
  exact_mod_cast refund49_sum D cut pole sites
 have claim:=Point39.aggregate53 (m:=.f) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*spatialDegree Wg) caps (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 (Or.inl hlog_le0) (by
  simp only[Point39.Fee53]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 p' d' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 have paid:=Point39.beginP53 t H (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (cut.natDegree:ℤ) (pole.natDegree:ℤ) (rebate49 D cut pole:ℤ) (by positivity) (by positivity) hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
   capG range min43
   (fun t' P' Q' qp rg sp vz val plus => by
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2 t' P' Q' qp rg sp vz val plus)
    simp only[Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,
     terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
     exact_mod_cast refund49_sum D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun hh=>by
    have heq:min H 2048=16:=by omega
    have w:=claim
    rw[heq] at w
    exact Point39.ledgerF65_of w (by positivity) (by positivity) (by positivity))
 dsimp only
 rcases paid with src|lo
 ·left
  have heq:min H 2048=16:=by omega
  have w:=claim
  rw[heq] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(Point39.choose53 j H rfl lo).1
 right
 refine ⟨.f,min H 2048,by decide,levels,(fun h=>by cases h),?_⟩
 unfold U at claim
 push_cast at claim ⊢
 exact claim
end GlobalBridge
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem charge4 {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H ≤ c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4 ≤ m:=by by_contra! h; nlinarith only[h,hg,hH]
 have mm:4 ≤ m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem bucket15 {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left; nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem zero_gap43 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=wall1_caseA_bounds pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.cross_formula
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0∨kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact (by have:=src h; omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
namespace Point39
def psiSpecE45:Spec:=⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
def auxSpecE45:Spec:=⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩
def specE45 (k:FifthJet.Trial):Spec :=
 match k with
 | .psi => psiSpecE45
 | .aux => auxSpecE45
 | .skip => skipSpec
variable {m b ν y z:ℤ}
private theorem psiInfoE45 (h:FifthJet.Trial.HigherE45 .psi m b ν y)
  (pole:m=0 → 0< z → min 0 b≤ y):Info psiSpecE45 m b ν y z:=by
 have x:=psiInfo h.1 pole
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b => (h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a => (h.2.1 rfl a).2,x.m4,x.m5,
  fun a b => ⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b => (h.2.2.1 rfl a b).2⟩
private theorem auxInfoE45 (h:FifthJet.Trial.HigherE45 .aux m b ν y) :
  Info auxSpecE45 m b ν y z:=by
 have x:=auxInfo (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
structure ValidE50 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero d H (K-r+w) z L xT yT → ∀ρ:ℤ,0≤ρ → (8*K-4*w-34-31*i≤ρ∧(P.C+20*Q≤P.B → 0<8*K-4*w-34-31*i → 5*(8*K-4*w-34-31*i)-40*r+66≤3*ρ)) → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  d.low*H+d.penalty*min 0 (4*(K-r+w))≤ yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  ∀ρ:ℤ,0≤ρ → 8*K-4*w-34-31*i≤ρ → 0≤ P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem Valid43.fee50 {t:ℤ} {d:Spec} {P:Weight} (v:Valid43 t d P):ValidE50 t d P 0:=by
 refine ⟨?_,v.far,v.near,?_⟩
 ·intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 ·intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5
end Point39
theorem Point39.applyE45 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:FifthJet.Branch) (V:ℤ)
  (k:FifthJet.Trial) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:ValidE50 t (specE45 k) P Q)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512 → n.secondDenominator=0) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G → H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ → (b % 2=0 → 0≤Λ) →
  -2≤h → (G=0 → 4∣b → 0≤h) → (4∣b → -1≤h) →
  (G=H → 0<b → b % 4=1 → 0≤h) →
  (G=0 → b = -1 → -1≤h) →
  FifthJet.Local branch (G/H) b 0 (Λ/H) V →
  (0<n.secondDenominator → 0≤V) →
  FifthJet.Trial.HigherE45 k (G/H) b 0 S →
  (k=.psi → G/H=0 → 0< n.secondDenominator → min 0 b≤ S) →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h) ∧
    FifthJet.Local branch (G/H) b ν (Λ/H) V∧FifthJet.Trial.HigherE45 k (G/H) b ν S) →
  ∀ρ:ℤ,0≤ρ → (8*K-4*w-34-31*δ≤ρ∧(P.C+20*Q≤P.B → 0<8*K-4*w-34-31*δ → 5*(8*K-4*w-34-31*δ)-40*r+66≤3*ρ)) →
  0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn qh
 let spec:=specE45 k
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
   (w0:FifthJet.Trial.HigherE45 k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
  unfold spec τ
  cases k with
  | psi => exact psiInfoE45 w0 (strong rfl)
  | aux => exact auxInfoE45 w0
  | skip => exact skipInfo w0.1
 have lp:=step 0 old fresh
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by clear * - hi; omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; clear * - this h; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   clear * - this hgp hi; omega
  exact (wall1_caseB_lt pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; clear * - this h; omega
  clear * - h hv hi; omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - hv hv'; omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·rw[h']; exact hr0
    rw[h']; exact he1 h h',
   by unfold r e; clear * - hj; omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zeroCost (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1 → e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (zero_gap43 pr h0) hn (fun h => ⟨src3 h,hv3 h⟩) zz ρ qn qh
 have gp:0<G:=by clear * - hH hg; omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg; omega
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1 → e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w≤ r → (2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py
   (farCost hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb; linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.source_lower
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0]; decide)
  have hhX : -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH; omega,by clear * - hs' hH; omega⟩)
  have nw:=nearCost hH hGdiv hg (step ν one two) hb0 hν hwit hΛ hx hx4
  have src3:v=1 → e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => ⟨hv3 h,src3 h⟩⟩ hhL hhX nw) (mul_nonneg qp qn)
 by_cases hw:w ≤ r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf; omega))) (mul_nonneg qp qn)
 obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by clear * - hH hgh; omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi; omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have m2:2*H≤ G → spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH; omega:0< H)).mpr mg
   have bt:0≤b:=by by_contra! h'; nlinarith only[ht,ht0,h',hH]
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H ≤ c:=by
   have m0:(G/H)%2≤1:=by clear * - hH; omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
  exact val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
   (fun _ => tm.2.imp (fun le => ⟨le,bucket15 hH ht le⟩) id)
   (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ρ qn qh.1
 exact False.elim (hLf bad.2.2.2.2.2.1)
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end Batch68PackOfJEApply45
