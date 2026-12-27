import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_big_01

import ProximityPrize.SubmissionBinaryLower.EarlyAux64






import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false

set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem early73at78:MixRules62 .psi 16 ⟨1261226765088,1261226765088,-1186755644160,415232635932,567549738372,-982782374304,-260005554148,69611097696,10368723011,0,0,0,-286442990784,0,39413336409,0,0⟩ 21464940858:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   linarith only[h.q.hc,h.q.hi,h.q.hv.1,un,ut,ue,yn,erz,z0x0,z0x1,d0x3]
  ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨d0x0,d0x1⟩:=mixZ
   linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,un,ut,ue,yn,erz,z0x0,d0x1]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,un,ut,ue,yn,erz,z0x0,d0x1]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,un,ut,ue,yn,erz,z0x0,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,ut,av,uk,ay,ez,az,z0x0,d0x2,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,ut,uk,yn,ez,kz,kwz,z0x0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,ut,uk,yn,ez,kz,kwz,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·obtain ⟨d0x0,d0x1⟩:=jointFarLeft73 mix z0x0
   rcases hf with d1x0|d1x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,ut,uv,yn,cm,hg,d0x1,d1x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,cm,hg,z0x0,d0x1,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=jointFarOne73 mix z0x0 (by decide)
    linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,yn,cm,ie,gr,her,z0x0,d1x2]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,yn,gr,z0x0,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,yn,gr,z0x0,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,yn,z0x0,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,z0x0,d1x0,d1x1,d2x0,d3x2]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,yn,cm,ie,gr,her,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,ut,uv,yn,cm,ie,gr,her,hw,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,ut,uv,yn,cm,ie,gr,her,hw,z0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,ut,uv,yn,cm,ie,gr,her,hw,z0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,hg,hk,hL,d0x0,d2x0,d2x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,yn,hg,hk,hL,d0x0,d2x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,hg,hk,wax1,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,yn,hg,hk,wax1,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,hg,hk,wax1,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,yn,hg,hk,wax1,d0x0,d2x0,d2x3,d3x0,d4x0]
      ·rcases step53 k (1) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hk,d0x0,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,uv,ay,hg,hk,wax0,wax1,d1x0,d2x3,d3x0,d4x0,d4x1,d4x2,d5x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,yn,ie,hk,g0x0,wax1,d2x3,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,av,ue,yn,hg,hk,lmu,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,un,ut,ue,yn,hk,g0x0,wax0,d2x2,d3x0,d4x0]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,hk,g0x0,wax0,d0x0,d2x2,d3x0,d5x0,d7x0]
         ·rcases step53 k (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,yn,hk,g0x0,wax0,d2x2,d3x0,d4x0,d5x0,d8x0]
        ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pole.1,re,yn,hk,g0x0,wax0,d2x2,d3x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,uk,ur,ay,hk,g0x0,wax0,d2x2,d3x0,d5x0,d5x1,d5x2]
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,hk,g0x0,wax0,d0x0,d2x2,d3x0,d3x5,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,vr,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,hk,g0x0,wax0,d2x2,d3x0,d3x5,d5x0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,cm,hk,hL,lmu2,g0x0,y2,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[g0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ut,av,yn,ay,hs,lmu2,g0x0,y2,d0x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ue,yn,hk,g0x0,y2,d1x1,d2x0,d3x0,d3x1]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,hk,lmu2,g0x0,y2,d0x0,d1x1,d2x0,d2x5,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,hk,g0x0,y2,d1x1,d2x0,d2x5,vr,d3x0,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ue,yn,hk,rv,lmu2,y2,d0x0,d1x0,d1x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,re,ut,ue,yn,hk,rv,lmu2,y2,d0x0,d1x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,ut,av,yn,hg,la,hw,high.eq,wax0,wax1,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,yn,hg,la,high.eq,wax0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,ay,hg,high.eq,wax0,d0x1,d1x1,d1x2]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ut,av,yn,hg,la,high.eq,wax0,wax1,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (10) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·rcases step53 w (21) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d4x0,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pole.1,yn,g0x0,wax0,d0x2,d1x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,d0x2,d1x0,d5x0,d6x0,d6x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.pay.pole.1,yn,g0x0,wax0,d0x2,d1x0,d2x0,d3x0,d4x0]
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,high.eq,g0x0,wax0,d0x2,d1x0,d3x0,d4x0]
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,g0x0,wax0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,d4x1,d4x2,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ay,high.eq,g0x0,wax0,d0x2,d1x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ay,hg,high.eq,wax0,d0x2,d1x0,d3x0,d4x2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,ay,hg,high.eq,wax0,d0x2,d1x1,d1x2]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,av,yn,lm,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d2x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.ha,ut,yn,lm,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,ut,yn,hg,high.eq,wax0,wax1,d0x2,d1x0,d2x0,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,ut,yn,hg,high.eq,wax0,wax1,d0x2,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d2x1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,d0x2,d1x0,d1x1,d1x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,av,yn,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
      ·rcases step53 k (17) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,ut,yn,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,ut,yn,hg,high.eq,eq7,d0x1,d1x0,d2x0,d3x0]
      ·rcases step53 k (17) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,ut,yn,hg,high.eq,eq7,d0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,ut,ay,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,ut,ay,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,d0x1,d1x0,d1x1,d1x5]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,ut,av,yn,ay,lm,high.eq,high.w2,g0x0,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases hb2 g0x0 with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,yn,la,high.eq,g0x0,g0x1,y2,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,yn,la,high.eq,g0x0,g0x1,y2,d1x0,d2x0,d2x1]
     ·rcases step53 r (21) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.pay.pole.1,yn,lm,high.w2,g0x0,g0x1,y2,d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,d3x0,d4x0]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.pole.1,ay,high.eq,high.w5,g0x0,g0x1,y2,d0x0,d1x0,d2x0,d4x0]
    ·rcases hb2 g0x0 with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,ay,high.eq,g0x0,g0x1,y2,d1x1,d1x2,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,ay,high.eq,g0x0,g0x1,y2,d1x1,d1x2,d2x0,d2x1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,um,ay,lm,high.w5,g0x0,g0x1,y2,d0x0,d1x1,d1x2,d2x0]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y2,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y2,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ut,av,yn,la,high.eq,g0x0,g0x1,y2,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,ut,av,yn,lm,la,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,ut,av,yn,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y2,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem priceAt16Aux73x92:MixRules62 .aux 16 ⟨1000000003000,1000000003000,-17563885107,64421192595,334925619210,-399346811782,46857304476,95249265285,85118135602,10,40531699149,9174875321,-308156309737,48806452047,32558869327,4145855893,4829681627⟩ 8134408674:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x1,z0x2,z0x3,d0x3,d0x4]
  ·rcases h.zero67 with d0x0|d0x0|d0x0|⟨d0x0,d0x1⟩|d0x0|d0x0|d0x0
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exfalso;linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pos,h.oddLimit,av,yn,ay,erz,az,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exfalso;linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.limit,h.pay.pos,h.pay.pole.1,av,ue,yn,ay,az,z0x0,z0x1,d1x1,d1x2,d2x2]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,re,ay,z0x0,d0x0,d2x0,d3x0]
      ·rcases step53 k (6) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,re,ez,ezr,z0x0,z0x1,d0x0,d1x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,rb,ezr,z0x1,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pos,h.oddLimit,av,ue,yn,ay,z0x0,z0x1,d0x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,re,ut,ay,ezr,z0x0,z0x1,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,yn,rb,ezr,z0x0,z0x1,d0x0,d1x1,d1x2]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pos,h.pay.floor,ay,erz,hz.hw,z0x0,z0x1,d0x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.cz,h.pay.pos,h.oddLimit,ut,av,yn,ay,ezr,z0x0,z0x1,d0x0,d1x1,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pos,re,ut,av,ay,az,z0x0,z0x1,d0x0,d1x1,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.cz,h.pay.pos,h.oddLimit,ut,av,yn,ay,ezr,z0x0,z0x1,d0x0,d1x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,ut,ay,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1,d3x0,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,re,ut,ur,ay,erz,z0x0,z0x1,d0x0,d1x1,d3x0,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,re,ut,ay,ezr,hz.hw,z0x0,z0x1,d1x1,d3x0,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,re,ut,ur,ay,erz,z0x0,z0x1,d0x0,d1x1,d3x0,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.oddLimit,re,ut,ur,ay,erz,z0x0,z0x1,d0x0,d1x1,d3x0,d4x3]
      ·rcases step53 a (5) with d4x0|d4x0
       ·rcases step53 k (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pos,ut,ay,erz,hz.hw,z0x0,z0x1,d1x1,d2x0,d3x0,d5x0]
        ·rcases step53 r (2) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ay,erz,hz.hw,z0x1,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,ay,az,z0x0,z0x1,d1x1,d3x0,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,ay,erz,z0x0,z0x1,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pos,re,ut,ay,ezr,hz.hw,z0x0,z0x1,d1x1,d3x1]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pos,h.oddLimit,yn,ay,ezr,az,z0x0,z0x1,d1x1,d3x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,av,yn,ay,z0x0,z0x1,d1x1,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,ut,yn,ay,erz,z0x0,z0x1,d1x1,d3x0,d4x0,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,h.pay.pole.1,yn,ezr,z0x0,z0x1,d1x1,d3x0,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pos,ut,ay,ezr,az,hz.hw,z0x0,z0x1,d1x1,d3x0,d4x0,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pos,h.oddLimit,ut,ur,yn,hz.hw,z0x0,z0x1,d1x1,d3x0,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,ut,yn,ezr,hz.hw,z0x0,z0x1,d1x1,d3x0,d4x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,ay,ezr,erz,z0x0,z0x1,d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ay,ezr,erz,az,z0x0,z0x1,d1x1,d3x0]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exfalso;linarith only[ut,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,ut,ay,ezr,az,z0x0,z0x1,d0x0,d1x1,d2x2,d3x2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.limit,h.pay.pos,h.pay.floor,ut,av,ay,erz,hz.hw,z0x0,z0x1,d0x0,d1x1,d1x2]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pos,re,ur,ay,ezr,z0x0,z0x1,d0x0,d0x1,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.limit,h.pay.pos,h.oddLimit,re,ut,ur,yn,ezr,z0x0,z0x1,d0x1,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,re,ut,ur,ay,ezr,z0x0,z0x1,d0x0,d0x1,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ay,ezr,hz.hw,z0x0,z0x1,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pos,re,ut,ay,ezr,z0x0,z0x1,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,h.pay.pole.1,yn,ezr,z0x0,z0x1,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,ezr,z0x0,z0x1,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ay,ezr,z0x0,z0x1,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.pay.pos,h.oddLimit,re,ut,av,ay,z0x0,z0x1,d0x0,d0x1,d1x1,d1x2]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,yn,ay,ezr,az,z0x0,z0x1,d0x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,ay,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,yn,ay,z0x0,z0x1,d0x0,d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,ut,ay,hz.hw,z0x0,z0x1,d0x0,d1x1,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,ut,ay,ezr,erz,z0x0,z0x1,d0x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pos,ut,yn,ay,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pos,ut,ay,ezr,az,hz.hw,z0x0,z0x1,d1x1,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,ut,yn,ay,hz.hw,z0x0,z0x1,d0x0,d1x1,d2x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ay,ezr,erz,az,z0x0,z0x1,d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ay,ezr,z0x0,z0x1,d0x0,d1x1,d2x3]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.pole.1,av,ay,z0x0,z0x1,d0x0,d1x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,ut,ay,ezr,erz,z0x0,z0x1,d1x1,d2x2,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,ut,ay,ezr,erz,z0x0,z0x1,d1x1,d2x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,ezr,erz,z0x0,z0x1,d1x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pos,ut,av,ay,az,hz.hw,z0x0,z0x1,d1x1,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,yn,erz,z0x0,z0x1,d1x1,d2x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,ut,ay,erz,z0x0,z0x1,d1x1,d2x0,d2x2,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,ut,av,ay,erz,z0x0,z0x1,d0x0,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,ut,av,ay,erz,z0x0,z0x1,d0x0,d1x1,d2x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,av,yn,ay,ezr,az,z0x0,z0x1,d0x0,d1x1,d1x2]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ay,ezr,az,z0x0,z0x1,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,ay,z0x0,z0x1,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ay,ezr,erz,z0x0,z0x1,d0x0,d1x1,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pos,ut,ay,erz,z0x0,z0x1,d0x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ay,ezr,az,z0x0,z0x1,d0x0,d1x1,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,yn,ezr,z0x0,z0x1,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,ut,yn,ay,ezr,hz.hw,z0x0,z0x1,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pos,ut,ay,ezr,erz,z0x0,z0x1,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,ut,ay,ezr,erz,az,z0x0,z0x1,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,h.pay.pos,ut,av,yn,ay,az,z0x0,z0x1,d0x0,d1x1,d1x2]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,yn,ay,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,h.pay.pos,ut,av,ay,ez,az,z0x0,z0x1,d0x0,d1x1,d1x2]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,av,ue,yn,ay,az,z0x0,z0x1,d0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,ay,z0x0,z0x1,d0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,erz,az,z0x0,z0x1,d0x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ue,yn,ay,rb,ezr,z0x0,z0x1,d0x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,ut,ue,ay,erz,az,z0x0,z0x1,d0x1,d2x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,re,ut,ay,ezr,z0x0,z0x1,d0x1,d1x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.floor,re,ut,av,ay,ezr,z0x0,z0x1,d0x1,d2x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,av,ue,yn,ay,az,z0x0,z0x1,d0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,yn,ezr,erz,az,z0x0,z0x1,d0x1,d1x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,yn,rb,ezr,erz,az,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ay,kwz,az,z0x0,z0x1,d0x1,d0x2,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,av,uk,ay,z0x1,d0x0,d0x1,d0x2,d2x0,d4x0,d4x1]
       ·rcases step53 r (4) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,yn,kwz,z0x1,d0x1,d0x2,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,yn,ay,z0x1,d0x0,d0x1,d0x2,d2x0,d3x0,d4x0,d4x1,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ay,z0x0,z0x1,d0x1,d0x2,d4x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,ut,av,ay,z0x0,z0x1,d0x1,d0x2,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ay,z0x0,z0x1,d0x1,d0x2,d4x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,ut,av,yn,ay,z0x1,d0x1,d0x2,d2x0,d4x1,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,ut,av,ay,rb,z0x1,d0x1,d0x2,d2x0,d4x1,d4x3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,av,yn,ay,kz,kwz,z0x1,d0x1,d0x2,d2x0,d3x0,ve]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uk,ay,kwz,z0x0,z0x1,d0x1,d0x2,d1x0,d1x2,d2x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.pay.pos,ut,av,uk,yn,ay,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ay,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    rcases splitMultiple53 hb0 (by decide) (-13) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,ut,uk,yn,hg,z0x1,d0x0,d1x1,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,yn,hg,z0x1,d0x0,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,yn,hg,z0x1,d0x0,d1x1,d2x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,uk,yn,hg,z0x1,d0x0,d1x1,d3x0,d3x1]
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    rcases step53 k (6) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (9) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,z0x1,d0x0,d1x1,d2x0,d3x0]
     ·rcases step53 k (5) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,z0x1,d0x0,d1x1,d4x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,z0x1,d0x0,d1x1,d3x0,d4x0]
    ·rcases step53 r (19) with d3x0|d3x0
     ·exfalso;linarith only[h.q.ha,hg,z0x0,d0x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (9) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,d3x0,d5x0]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ay,cm,z0x1,d0x0,d1x1,d2x0,d5x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,rb,z0x1,d0x0,d1x1,d4x0,d4x1]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,rb,z0x1,d0x0,d1x1,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,hw,z0x1,d0x0,d1x1,d4x0]
  ·obtain ⟨d0x0,d0x1,d0x2⟩:=jointFarOne73 mix z0x0 (by decide)
   rcases h.far1 hg more z0x0 with d1x0|d1x0
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases hf with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,hg,z0x0,z0x1,d0x2,d3x0]
     ·rcases step53 r (17) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,z0x0,z0x1,d0x2,d1x0,d3x0,d4x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (8) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,d4x0,d6x0]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,yn,cm,z0x0,z0x1,d0x2,d1x0,d2x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,av,yn,z0x0,z0x1,d0x2,d1x0,d3x0,d5x0]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,lf,z0x0,z0x1,d0x2,d3x0,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,av,yn,lf,z0x0,z0x1,d0x2,d3x0,d5x0]
    ·rcases hf with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,hg,z0x0,z0x1,d0x2,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,av,ay,hg,z0x0,z0x1,d0x2,d1x0,d2x1,d2x2,d3x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,yn,ay,cm,gr,z0x0,z0x1,d0x2,d1x0]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,hg,z0x0,z0x2,d0x2,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ay,cm,ef,her,z0x0,z0x2,d0x1,d0x2,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,rb,hw,z0x2,d0x2,d2x0,d3x0,d3x1]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,lf,z0x2,d0x2,d2x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,hw,z0x2,d0x2,d2x0,d3x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,hg,z0x0,z0x2,d0x2,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,av,ay,hg,ef,z0x0,z0x2,d0x1,d0x2,d1x1,d1x2,d2x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,hg,z0x0,z0x2,d0x1,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,yn,cm,her,hw,z0x2,d0x0,d0x1,d1x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,rb,hw,z0x2,d0x1,d2x0,d3x0,d3x1]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,lf,z0x2,d0x1,d2x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,hw,z0x2,d0x1,d2x0,d3x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exfalso;linarith only[ut,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.floor,av,ay,ef,gr,her,z0x2,d0x0,d0x1,d2x2]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,av,yn,ay,cm,ef,gr,her,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,ut,av,yn,ay,cm,gr,her,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·obtain ⟨d1x0,d1x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,hs,hX,lmu,wax1,d0x0,d1x0,d1x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,ut,av,yn,hg,hk,lmu,wax0,wax1,d0x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,av,yn,rb,hg,hs,xmu,wax1,wax3,d0x0,d1x0,d1x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,ut,av,yn,hg,hk,xmu,wax0,wax1,wax3,d0x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,av,yn,rb,hg,hs,lmu,xmu,wax3,d0x0,d1x0,d1x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ay,hg,hk,lmu,xmu,wax0,wax3,d0x0,d2x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ay,hk,lmu,xmu,wax0,wax3,d0x0,d2x3,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (3) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ay,hg,hk,lmu,xmu,wax0,wax3,d0x0,d2x3,d3x2,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ay,hk,lmu,xmu,wax0,wax3,d0x0,d2x3,d3x2,d4x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,cm,rb,hs,lmu,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,cm,hk,lmu,xmu,g0x0,wax2,d0x0,d2x2,d3x0]
     ·have d4x0:=d3x0
      have d4x1:=d3x1
      rcases step53 k (0) with d5x0|d5x0
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,yn,cm,hk,g0x0,wax0,wax1,wax2,d2x2,d5x0]
      ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
       ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,yn,cm,hk,g0x0,wax0,wax1,wax2,d2x2,d5x0,d6x0]
       ·have vr:=hv d6x0
        linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,av,yn,ay,cm,hk,g0x0,wax0,wax1,wax2,d2x2,d6x0,d6x3,vr]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,rb,hs,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,rb,hs,lmu,xmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,hk,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,ut,ue,yn,rb,hk,xmu2,g0x0,y2,y,d0x0,d1x0,d2x1,d3x0]
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,ut,av,yn,hk,lmu2,xmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0]
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,yn,hk,xmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,yn,hk,xmu2,y2,y,d2x0,d2x1,d3x0,d3x1,d4x1,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,yn,hk,xmu2,y2,y,d2x0,d2x1,d3x0,d3x1,d4x1,d5x0,d6x0]
         ·have vr:=hv d6x0
          linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,av,yn,ay,hk,xmu2,y2,y,d2x0,d2x1,d3x0,d3x1,d4x1,d6x0,d6x3,vr]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.limit,h.pay.pos,ut,av,yn,cm,rb,hk,lmu2,xmu2,y2,y,d0x0,d1x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,la,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,la,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,ay,hg,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (14) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,la,high.eq,g0x0,wax0,wax1,d0x1,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,yn,cm,la,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,av,ay,high.eq,g0x0,wax0,wax1,d0x1,d2x1,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ay,hg,lm,la,high.eq,wax1,wax2,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases step53 r (11) with d1x0|d1x0
    ·rcases step53 i (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,la,high.eq,wax0,wax1,wax2,d0x2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,la,high.eq,wax0,wax1,wax2,d0x2,d2x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,d1x0,d4x0]
       ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,yn,ay,cm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0,d4x0]
      ·rcases step53 r (12) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,la,high.eq,wax0,wax1,wax2,d0x2,d3x0,d4x0]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,av,ay,cm,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d3x0,d3x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ay,hg,high.eq,wax0,wax1,wax2,d0x2,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.floor,av,yn,cm,lm,la,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·linarith only[h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,ut,av,yn,cm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x2,d1x3,d2x0]
     ·rcases step53 a (0) with d3x0|d3x0
      ·linarith only[h.q.hX,h.q.hv.1,h.cz,ut,av,yn,cm,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x3,d2x0,d3x0]
      ·rcases step53 i (0) with d4x0|d4x0
       ·linarith only[h.q.hX,h.q.hv.1,h.cz,ut,av,yn,cm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d1x2,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pos,ut,yn,cm,high.eq,wax0,wax1,wax2,d0x2,d1x0,d1x2,d3x0,d4x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,av,yn,ay,cm,lm,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x2,d3x1]
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (13) with d5x0|d5x0
        ·linarith only[h.q.hX,h.q.hv.1,h.cz,ut,ay,cm,lm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,ay,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x3,d3x0,d5x0]
       ·linarith only[h.q.hX,h.q.he.2,h.cz,h.pay.pos,ut,av,yn,cm,lm,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x1,d1x3,d4x0]
      ·linarith only[h.q.hX,h.q.hv.1,h.cz,h.pay.pos,ut,av,yn,cm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d3x1,d3x2,d3x3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
       ·linarith only[h.q.hX,h.q.he.2,h.cz,h.pay.pos,ut,ay,cm,lm,high.w2,high.w5,wax0,wax1,wax2,d0x2,d1x0,d3x1,d3x3,d4x0]
       ·linarith only[h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,ay,cm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x3,d4x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,av,ay,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x3,d2x0]
    ·linarith only[h.q.hX,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,ie,lm,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x3,d1x4]
    ·linarith only[h.q.hX,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,ie,lm,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x3,d1x4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.floor,av,yn,cm,lm,high.w5,g0x0,wax0,wax1,d0x1,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,ut,av,yn,cm,lm,high.w5,g0x0,wax0,wax1,d0x1,d1x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.floor,ut,av,yn,cm,lm,high.w5,g0x0,wax0,y7,d0x1,d1x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,av,ay,cm,lm,high.w5,g0x0,wax0,y7,d0x1,d1x1,d1x3,d1x4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,ut,av,yn,cm,lm,high.w5,g0x0,wax0,wax1,d0x1,d1x3]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.floor,av,yn,cm,lm,high.w5,g0x0,wax1,ge8,d0x1,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,ut,av,yn,cm,lm,high.w5,g0x0,wax1,ge8,d0x1,d1x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,yn,cm,lm,high.w5,g0x0,wax1,ge8,d0x1,d1x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,ay,cm,lm,high.w5,g0x0,wax1,ge8,d0x1,d1x1,d1x4]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,h.pay.floor,ut,av,yn,cm,lm,high.w5,g0x0,wax1,ge8,d0x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,lm,la,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,yn,cm,lm,lb,high.eq,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71ScoreEarly60x117z10:MixRules62 .aux 16 ⟨10598995443,4799499222,-5082333272,1903621035,1827251388,-1750952677,-516506612,0,788762890,682317879,0,60000006000,-1718921110,397020723,149984257,7565531,11526881⟩ 66170104:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,h.cz,un,ut,ezr,kz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,un,ut,ezr,kz,z0x1,z0x2,z0x3,d0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,z0x0,z0x1,d0x1,d0x2]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,kwz,z0x1,d0x0,d0x1,d0x2,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x1,d0x0,d0x1,d0x2,d2x0,d2x3,d2x5,ve,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,z0x0,z0x1,d0x1,d0x2,d2x0,d2x5,ve,d3x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,un,ut,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·obtain ⟨d0x0,d0x1⟩:=jointFarLeft73 mix z0x0
   rcases hf with d1x0|d1x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x1,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=jointFarOne73 mix z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x1,d0x0,d1x2,d2x0]
    ·rcases step53 w (14) with d3x0|d3x0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,z0x0,z0x1,d0x0,d1x2,d2x0,d3x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x2,d0x1,d0x2,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,her,z0x2,d0x0,d0x1,d0x2,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,hL,hX,wax1,d0x0,d2x0,d2x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax1,d0x0,d2x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
     ·rcases step53 w (5) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d3x0,d4x0]
     ·rcases step53 w (4) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,d2x3,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,ie,hk,g0x0,wax1,wax2,wax3,d2x3,d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hk,g0x0,wax1,wax2,wax3,d2x3,d3x0,d5x0,d6x0]
       ·have vr:=hv d5x0
        rcases step53 k (4) with d6x0|d6x0
        ·exfalso;linarith only[d4x0,d5x3,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hk,g0x0,wax1,wax2,wax3,d2x3,d4x0,d5x0,d5x5,d6x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ue,hk,rv,lmu,xmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.cz,re,un,ut,hk,rv,g0x0,wax0,wax1,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,re,un,ut,av,cm,hk,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,un,ut,av,cm,hk,rv,lmu,xmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,un,ut,hk,rv,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu2,xmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,xmu2,y2,y,d1x0,d2x0,d2x1,d3x0,d4x0,d4x1]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d3x5,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,xmu2,y2,y,d1x0,d2x0,d2x1,d3x0,d3x5,vr,d4x0,d4x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,un,ut,cm,hk,rv,lmu2,xmu2,y2,y,d0x0,d1x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x2,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[ay,d3x1,d4x0]
       ·rcases step53 r (12) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,d0x2,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x1,d2x5]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1,d2x2,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x2,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
theorem pay71ScoreEarly60x117z3:MixRules62 .aux 16 ⟨28428476341,13714239670,-14909548853,5837151819,5658361580,-5622249210,-1589824253,0,2543382926,3403514939,0,60000006000,-5313880431,1283102802,428569896,1737991,42959569⟩ 213850450:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,kz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,un,ut,ezr,erz,kz,z0x1,z0x2,z0x3,d0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1,d0x1,d0x2]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,z0x1,d0x0,d0x1,d0x2,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x1,d0x0,d0x1,d0x2,d2x0,d2x3,d2x5,ve,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,z0x0,z0x1,d0x1,d0x2,d2x0,d2x5,ve,d3x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ez,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·obtain ⟨d0x0,d0x1⟩:=jointFarLeft73 mix z0x0
   rcases hf with d1x0|d1x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,z0x0,z0x1,d0x1,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=jointFarOne73 mix z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x1,d0x0,d1x2,d2x0]
    ·rcases step53 w (14) with d3x0|d3x0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d1x2,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,z0x0,z0x1,d0x0,d1x2,d3x0,d4x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,z0x0,z0x1,d0x0,d1x2,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,z0x0,z0x1,d0x0,d1x2,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,z0x0,z0x1,d0x0,d1x2,d2x0,d4x0,d4x1]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x2,d0x1,d0x2,d1x0]
    ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,ie,ef,her,z0x0,z0x2,d0x1,d0x2,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,hX,wax1,d0x0,d2x0,d2x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax1,d0x0,d2x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
     ·rcases step53 w (5) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d3x0,d4x0]
     ·rcases step53 w (4) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,d2x3,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,ie,hk,hs,g0x0,wax1,wax2,wax3,d2x3,d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hk,g0x0,wax1,wax2,wax3,d2x3,d3x0,d5x0,d6x0]
       ·have vr:=hv d5x0
        linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax1,wax2,wax3,d2x3,d4x0,d5x0,d5x5]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.ha,h.bi,h.so,h.cz,re,un,ut,hk,rv,lmu,xmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,h.cz,re,un,ut,hk,rv,g0x0,wax0,wax1,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hk,hL,hX,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,re,un,ut,av,cm,hk,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,re,un,ut,av,cm,hk,lmu,xmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,hk,rv,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu2,xmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,xmu2,y2,y,d1x0,d2x0,d2x1,d3x0,d4x0,d4x1]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d3x5,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,xmu2,y2,y,d1x0,d2x0,d2x1,d3x0,d3x5,vr,d4x0,d4x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,un,ut,cm,hk,rv,lmu2,xmu2,y2,y,d0x0,d1x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x2,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[ay,d3x1,d4x0]
       ·rcases step53 r (12) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,d0x2,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x1,d2x5]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 k (13) with d4x0|d4x0
       ·rcases step53 r (10) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x2,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x3,d3x0,d4x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d5x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x3,d3x0,d4x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d5x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
