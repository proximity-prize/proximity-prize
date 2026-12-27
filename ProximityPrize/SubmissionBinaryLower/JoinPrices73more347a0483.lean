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
theorem early73at125:MixRules62 .aux 16 ⟨520843550297,520843550297,-958455877721,373536881248,418575416893,-728731249180,-147306666061,0,179558737857,1000000000010,0,0,-330490888124,91892760948,16276360853,0,3961504706⟩ 15315460158:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,un,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,un,ezr,erz,z0x0,z0x1,d0x1,d0x2]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,d4x0,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ez,z0x0,z0x1,d0x2,d3x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ay,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d4x1,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,kwz,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ez,z0x0,z0x1,d0x2,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,uk,z0x0,z0x1,d0x2,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,kz,z0x0,z0x1,d0x2,d1x0,d2x0,d2x5,ve]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,uk,ez,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,uk,ez,kwz,z0x1,d0x0,d0x1]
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
   ·linarith only[h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,un,uv,uk,cm,hg,ie,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,cm,hg,ie,z0x0,z0x1,d0x1,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=jointFarOne73 mix z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,um,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,um,uv,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,um,uv,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,um,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,um,cm,hg,ie,z0x0,z0x2,d0x1,d0x2,d1x0]
    ·linarith only[h.q.he.1,h.b0,h.cz,un,av,cm,hg,ie,ef,hw,z0x0,z0x2,d0x1,d0x2,d1x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,uv,cm,ie,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.cz,uv,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.cz,uv,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,um,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,um,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     rcases step53 w (5) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hc,h.q.hi,h.cz,um,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
      ·have vr:=hv d4x0
       linarith only[h.q.hc,h.q.hv.2,h.cz,hg,ie,hk,hs,wax0,wax1,wax3,d1x0,d2x3,d4x0,d4x5]
     ·rcases step53 k (1) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,um,ie,hk,g0x0,wax1,wax3,d2x3,d3x0,d4x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hr,h.b0,h.so,h.cz,av,ur,ie,hk,rv,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,uk,ur,hk,rv,g0x0,wax0,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,un,av,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,un,av,cm,ie,hk,rv,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hr,h.q.hs,h.b0,h.so,h.cz,un,av,cm,ie,hk,lmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,re,ur,ie,hk,lmu2,g0x0,y2,y,d0x0,d1x0,d2x1]
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,um,ie,hk,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,uk,ie,hk,rv,y2,y,d1x0,d2x0,d2x1,d3x0,d3x1]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,re,ur,cm,ie,hk,lmu2,y2,y,d0x0,d1x0,d2x1]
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
    linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,hg,ie,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,hg,ie,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·rcases step53 k (9) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·rcases step53 i (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.cz,av,ie,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d3x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·rcases step53 k (10) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,ie,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d5x0,d6x0]
         ·exfalso;linarith only[d3x0,d6x4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,hg,ie,high.eq,wax0,wax2,d0x2,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,hg,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,um,hg,ie,high.eq,wax0,wax2,d0x2,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases step53 p (65) with d4x0|d4x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,d2x0,d3x0,d4x0,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0,d4x0,d5x1,d6x0]
       ·rcases step53 k (13) with d5x0|d5x0
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exfalso;linarith only[d2x0,d6x0]
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,hg,lm,d2x0,d3x0,d8x0]
           ·linarith only[h.q.hc,h.cz,um,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d5x0,d7x0,d8x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,av,hg,high.eq,wax0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,g0x0,wax0,wax1,wax2,d0x2,d1x0,d5x0,d6x0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·rcases step53 r (10) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d6x0]
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 p (82) with d8x0|d8x0
           ·rcases step53 k (13) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d5x0,d6x0,d9x0,d10x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
              ·linarith only[h.q.hc,h.cz,ay,ie,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d6x0,d7x0,d10x0,d11x0]
              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d5x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.cz,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d5x0,d6x0,d7x0,d9x0]
           ·rcases step53 k (13) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d5x0,d6x0,d9x0,d10x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
              ·linarith only[h.q.hc,h.cz,ay,ie,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d6x0,d7x0,d10x0,d11x0]
              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d5x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.cz,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d5x0,d6x0,d7x0,d9x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d5x0,d7x2]
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 k (13) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hv.1,h.cz,ie,high.w5,g0x0,wax0,wax1,wax2,d0x2,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,g0x0,wax0,wax1,wax2,d0x2,d1x0,d5x0,d6x0,d7x0]
         ·rcases step53 p (49) with d7x0|d7x0
          ·rcases step53 k (13) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
            ·rcases step53 r (12) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.cz,um,ie,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d8x0,d10x0]
           ·rcases step53 r (12) with d9x0|d9x0
            ·exfalso;linarith only[hg,high.eq,wax0,d6x2,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,g0x0,wax0,wax1,wax2,d0x2,d1x0,d8x0,d9x0]
          ·rcases step53 k (13) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
            ·rcases step53 r (12) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.cz,um,ie,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d8x0,d10x0]
           ·rcases step53 r (12) with d9x0|d9x0
            ·exfalso;linarith only[hg,high.eq,wax0,d6x2,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,g0x0,wax0,wax1,wax2,d0x2,d1x0,d8x0,d9x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x1,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x3,d4x0,d6x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.cz,ut,high.w5,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x3,d4x0,d6x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.cz,ut,high.w5,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d7x0]
    ·linarith only[h.q.hc,h.q.hi,h.cz,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,ie,lm,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,ie,lm,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,ie,lm,high.eq,g0x0,g0x1,y,y2]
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
theorem early73at128:MixRules62 .aux 16 ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ 105628828:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,un,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,re,un,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,re,un,ezr,erz,z0x0,z0x1,d0x1,d0x2]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,re,un,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,re,un,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,d4x0,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ez,z0x0,z0x1,d0x2,d3x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ay,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d4x1,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,kwz,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ez,z0x0,z0x1,d0x2,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,uk,z0x0,z0x1,d0x2,d1x0,d2x0,d3x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,z0x1,d0x0,d0x2,d1x0,d1x3,d1x5,ve,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,kz,z0x0,z0x1,d0x2,d1x0,d1x5,ve,d2x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uv,uk,ez,kz,kwz,z0x1,d0x0,d0x1]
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
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,uv,uk,cm,hg,ie,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,av,cm,hg,ie,z0x0,z0x1,d0x1,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=jointFarOne73 mix z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,un,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,av,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,uv,ie,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,uv,ie,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,un,uv,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,av,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,uv,cm,hg,ie,z0x0,z0x2,d0x1,d0x2,d1x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,un,av,cm,hg,ie,ef,z0x0,z0x2,d0x1,d0x2,d1x0]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.cz,uv,cm,ie,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.cz,uv,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.cz,uv,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
     linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,uv,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
     ·rcases step53 w (5) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.cz,uv,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d3x0,d4x0]
     ·rcases step53 k (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,um,ie,hk,g0x0,wax1,wax3,d2x3,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,hk,g0x0,wax1,wax3,d2x3,d3x0,d4x0,d5x0]
       ·have vr:=hv d5x0
        linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,ie,hk,g0x0,wax1,wax3,d2x3,d3x0,d5x0,d5x5]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,av,ue,ie,hk,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ur,ie,hk,rv,g0x0,wax0,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,av,ue,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,av,cm,ie,hs,rv,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,un,av,cm,ie,hs,rv,lmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,uv,ur,ie,hk,rv,lmu2,g0x0,y2,y,d0x0,d1x0,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hv.2,h.b0,h.so,h.cz,um,ie,hk,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.he.1,h.q.hr,h.cz,un,uk,ie,hs,y2,y,d1x0,d2x0,d2x1,d3x0,d4x0,d4x1]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hv.2,h.b0,h.so,h.cz,ie,hk,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d3x5,d4x0]
       ·linarith only[h.q.hi,h.b0,h.so,h.cz,ie,hk,y2,y,d1x0,d2x0,d2x1,d3x0,d3x5,vr,d4x0,d4x1]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,uv,ur,cm,ie,hk,rv,lmu2,y2,y,d0x0,d1x0,d2x1]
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
    linarith only[h.q.hc,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·rcases step53 k (9) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·rcases step53 i (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.cz,av,ie,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d3x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d2x0,d4x0,d5x0]
        ·rcases step53 k (10) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,ie,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.so,h.cz,hg,ie,high.eq,wax0,wax2,d0x2,d2x0,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,hg,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.so,h.cz,um,uv,hg,ie,high.eq,wax0,wax2,d0x2,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases step53 p (65) with d4x0|d4x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,d2x0,d3x0,d4x0,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0,d4x0,d5x1,d6x0]
       ·rcases step53 k (13) with d5x0|d5x0
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exfalso;linarith only[d2x0,d6x0]
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,hg,lm,d2x0,d3x0,d8x0]
           ·linarith only[h.q.hc,h.cz,um,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d5x0,d7x0,d8x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,av,hg,high.eq,wax0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,g0x0,wax0,wax1,wax2,d0x2,d1x0,d5x0,d6x0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·rcases step53 r (10) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d6x0]
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 p (82) with d8x0|d8x0
           ·rcases step53 k (13) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d5x0,d6x0,d9x0,d10x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
              ·linarith only[h.q.hc,h.cz,ay,ie,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d6x0,d7x0,d10x0,d11x0]
              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d5x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.cz,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d5x0,d6x0,d7x0,d9x0]
           ·rcases step53 k (13) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d5x0,d6x0,d9x0,d10x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
              ·linarith only[h.q.hc,h.cz,ay,ie,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d6x0,d7x0,d10x0,d11x0]
              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d5x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.cz,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d5x0,d6x0,d7x0,d9x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d5x0,d7x2]
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 k (13) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hv.1,h.cz,ie,high.w5,g0x0,wax0,wax1,wax2,d0x2,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,g0x0,wax0,wax1,wax2,d0x2,d1x0,d5x0,d6x0,d7x0]
         ·rcases step53 p (49) with d7x0|d7x0
          ·rcases step53 k (13) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
            ·rcases step53 r (12) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.cz,um,ie,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d8x0,d10x0]
           ·rcases step53 r (12) with d9x0|d9x0
            ·exfalso;linarith only[hg,high.eq,wax0,d6x2,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,g0x0,wax0,wax1,wax2,d0x2,d1x0,d8x0,d9x0]
          ·rcases step53 k (13) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
            ·rcases step53 r (12) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.cz,um,ie,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d8x0,d10x0]
           ·rcases step53 r (12) with d9x0|d9x0
            ·exfalso;linarith only[hg,high.eq,wax0,d6x2,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,g0x0,wax0,wax1,wax2,d0x2,d1x0,d8x0,d9x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x1,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x3,d4x0,d6x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.cz,ut,high.w5,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x3,d4x0,d6x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.cz,ut,high.w5,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d7x0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d1x4,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x0,d1x1,d2x2]
     ·exfalso;linarith only[ie,high.w2,d1x0,d1x1,d2x1]
     ·exfalso;linarith only[ie,high.w2,d1x0,d1x1,d2x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,ie,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,av,ie,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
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
theorem early73at133:MixRules62 .aux 16 ⟨3984967057,3984967057,-9999999700,2866962215,3204577454,-6071539629,-1118004562,67799782,1400273041,8158112512,0,0,-2544567295,713973212,124530211,0,29057049⟩ 118995535:=by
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.cz,un,ut,ue,yn,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,un,ut,ue,yn,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,re,un,ut,ur,yn,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,re,un,ut,ur,yn,ezr,erz,z0x0,z0x1,d0x1,d0x2]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,un,ut,ue,yn,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,un,ut,ue,yn,ezr,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,d4x0,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,yn,kwz,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ay,ez,az,z0x0,z0x1,d0x2,d3x0,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d4x1,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ez,z0x0,z0x1,d0x2,d3x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,uk,ay,z0x0,z0x1,d0x2,d1x0,d2x0,d3x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,yn,z0x1,d0x0,d0x2,d2x0,d2x3,d2x5,ve,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,yn,kz,z0x0,z0x1,d0x2,d2x0,d2x5,ve,d3x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,ut,uk,yn,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ut,uk,yn,ez,kz,kwz,z0x1,d0x0,d0x1]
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
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,uk,yn,cm,hg,ie,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x1,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=jointFarOne73 mix z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,yn,ie,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,yn,ie,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hv.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,cm,hg,ie,z0x0,z0x2,d0x1,d0x2,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,av,yn,cm,hg,ie,ef,z0x0,z0x2,d0x1,d0x2,d1x0]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.cz,ut,uv,yn,cm,ie,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.cz,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.cz,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     rcases step53 w (5) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hc,h.q.hi,h.cz,um,ut,av,ay,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
      ·have vr:=hv d4x0
       rcases splitGap53 h.q.hp (by decide) (3) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,d0x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,yn,ie,hk,hs,g0x0,wax1,wax3,d2x3,d4x0,d4x5,d5x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,um,ut,av,ay,ie,hk,g0x0,wax1,wax3,d2x3,d3x0,d4x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,ut,av,ur,yn,ie,hk,rv,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,ie,hk,rv,g0x0,wax0,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,re,un,ut,av,yn,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hr,h.q.hs,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,hs,rv,lmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,ie,hk,rv,lmu2,g0x0,y2,y,d0x0,d1x0,d2x1]
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,ie,hk,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0]
      ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,ie,hk,rv,y2,y,d1x0,d2x0,d2x1,d3x0,d3x1]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,cm,ie,hk,rv,lmu2,y2,y,d0x0,d1x0,d2x1]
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
    linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·rcases step53 k (9) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·rcases step53 i (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.cz,ut,av,yn,ie,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d3x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·rcases step53 k (10) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,ay,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d4x0,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,yn,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d4x0,d5x0,d6x0]
         ·exfalso;linarith only[d3x0,d6x4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ay,hg,ie,high.eq,wax0,wax2,d0x2,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,hg,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,um,ay,hg,ie,high.eq,wax0,wax2,d0x2,d2x1,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases step53 p (65) with d4x0|d4x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,d2x0,d3x0,d4x0,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1,d3x0,d4x0,d6x0]
       ·rcases step53 k (13) with d5x0|d5x0
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exfalso;linarith only[d2x0,d6x0]
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,hg,lm,d2x0,d3x0,d8x0]
           ·linarith only[h.q.hc,h.cz,um,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d5x0,d7x0,d8x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,av,hg,high.eq,wax0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d5x0,d6x0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·rcases step53 r (10) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d6x0]
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 p (82) with d8x0|d8x0
           ·rcases step53 k (13) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d5x0,d6x0,d9x0,d10x0]
             ·rcases step53 k (12) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
              ·linarith only[h.q.hc,h.cz,yn,ie,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d4x1,d6x0,d7x0,d8x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,yn,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d4x1,d5x0,d6x0,d7x0,d8x0,d9x0]
           ·rcases step53 k (13) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d5x0,d6x0,d9x0,d10x0]
             ·rcases step53 k (12) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
              ·linarith only[h.q.hc,h.cz,yn,ie,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d3x0,d6x0,d7x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.cz,yn,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d3x0,d5x0,d6x0,d7x0,d9x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d5x0,d7x2]
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 k (13) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hv.1,h.cz,ay,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d3x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0,d5x0,d6x0,d7x0]
         ·rcases step53 p (49) with d7x0|d7x0
          ·rcases step53 k (13) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
            ·rcases step53 r (12) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d4x1,d7x0,d8x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d4x1,d6x2,d7x0,d8x0]
          ·rcases step53 k (13) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
            ·rcases step53 r (12) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.cz,um,ie,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0,d8x0,d9x0,d10x0]
           ·rcases step53 r (12) with d9x0|d9x0
            ·exfalso;linarith only[hg,high.eq,wax0,d6x2,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0,d8x0,d9x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.ha,h.cz,ut,yn,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x1,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,ut,yn,hg,high.eq,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.cz,ut,ay,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x3,d4x0,d6x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.cz,ut,ay,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x3,d4x0,d6x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d7x0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d1x4,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x0,d1x1,d2x2]
     ·exfalso;linarith only[ie,high.w2,d1x0,d1x1,d2x1]
     ·exfalso;linarith only[ie,high.w2,d1x0,d1x1,d2x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,ut,uv,av,ay,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,ut,uv,av,ay,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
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
theorem early73at134:MixRules62 .aux 16 ⟨3988745929,3988745929,-9999999700,2866201591,3206822106,-5991335457,-1122544058,41759779,1391408779,8075613497,0,0,-2540825283,710452394,124648301,0,29566791⟩ 118408732:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.cz,re,un,ut,yn,ezr,erz,kz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,re,un,ut,yn,ezr,erz,kz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,un,ut,yn,ezr,erz,hz.hw,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,un,ut,yn,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d0x2]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,un,ut,yn,ezr,erz,hz.hw,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,un,ut,yn,ezr,erz,hz.hw,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,d4x0,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,yn,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ay,ez,az,z0x0,z0x1,d0x2,d3x0,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d4x1,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,kwz,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ez,z0x0,z0x1,d0x2,d3x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,z0x0,z0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,uk,ay,z0x0,z0x1,d0x2,d1x0,d2x0,d3x0,d3x1,d3x2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,yn,z0x1,d0x0,d0x2,d1x0,d1x3,d1x5,ve,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,yn,kz,z0x0,z0x1,d0x2,d1x0,d1x5,ve,d2x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,ut,av,uk,yn,ay,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,ut,av,uk,yn,ay,ez,kz,kwz,z0x1,d0x0,d0x1]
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
   ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,uk,yn,cm,hg,ie,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x1,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=jointFarOne73 mix z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,ie,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,ie,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.he.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,cm,hg,ie,z0x0,z0x2,d0x1,d0x2,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,ut,av,yn,cm,hg,ie,ef,her,z0x0,z0x2,d0x1,d0x2,d1x0]
   ·linarith only[h.q.hL,h.q.hi,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,hg,ie,hk,hL,wax1,d0x0,d2x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     rcases step53 w (5) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hc,h.q.hi,h.cz,um,ut,av,ay,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
      ·have vr:=hv d4x0
       rcases splitGap53 h.q.hp (by decide) (3) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,d0x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,yn,ie,hk,hs,g0x0,wax1,wax3,d2x3,d4x0,d4x5,d5x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,um,ut,av,ay,ie,hk,g0x0,wax1,wax3,d2x3,d3x0,d4x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,ut,av,ur,yn,ie,hk,rv,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,ie,hk,rv,g0x0,wax0,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,hs,rv,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,hs,rv,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,hk,rv,lmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,ie,hk,rv,lmu2,g0x0,y2,y,d0x0,d1x0,d2x1]
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.b0,h.so,h.cz,um,ut,uv,av,ay,ie,hk,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0]
      ·linarith only[h.q.he.1,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,ie,hk,rv,y2,y,d1x0,d2x0,d2x1,d3x0,d3x1]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,ut,ur,yn,cm,ie,hk,rv,lmu2,y2,y,d0x0,d1x0,d2x1]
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
    linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,ie,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,ie,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·rcases step53 k (9) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·rcases step53 i (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.cz,ut,av,yn,ie,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d3x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·rcases step53 k (10) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,ay,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d4x0,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,yn,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d4x0,d5x0,d6x0]
         ·exfalso;linarith only[d3x0,d6x4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ay,hg,ie,high.eq,wax0,wax2,d0x2,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ay,hg,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,um,ay,hg,ie,high.eq,wax0,wax2,d0x2,d2x1,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases step53 p (65) with d4x0|d4x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,d2x0,d3x0,d4x0,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1,d3x0,d4x0,d6x0]
       ·rcases step53 k (13) with d5x0|d5x0
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exfalso;linarith only[d2x0,d6x0]
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,hg,lm,d2x0,d3x0,d8x0]
           ·linarith only[h.q.hc,h.cz,um,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d5x0,d7x0,d8x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,av,hg,high.eq,wax0,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d5x0,d6x0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·rcases step53 r (10) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d6x0]
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 p (82) with d8x0|d8x0
           ·rcases step53 k (13) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d5x0,d6x0,d9x0,d10x0]
             ·rcases step53 k (12) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
              ·linarith only[h.q.hc,h.cz,yn,ie,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d4x1,d6x0,d7x0,d8x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,yn,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d4x1,d5x0,d6x0,d7x0,d8x0,d9x0]
           ·rcases step53 k (13) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d5x0,d6x0,d9x0,d10x0]
             ·rcases step53 k (12) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
              ·linarith only[h.q.hc,h.cz,yn,ie,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d3x0,d6x0,d7x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.cz,yn,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d3x0,d5x0,d6x0,d7x0,d9x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d5x0,d7x2]
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 k (13) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hv.1,h.cz,ay,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d3x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0,d5x0,d6x0,d7x0]
         ·rcases step53 p (49) with d7x0|d7x0
          ·rcases step53 k (13) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
            ·rcases step53 r (12) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d4x1,d7x0,d8x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d4x1,d6x2,d7x0,d8x0]
          ·rcases step53 k (13) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
            ·rcases step53 r (12) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.cz,um,ie,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0,d8x0,d9x0,d10x0]
           ·rcases step53 r (12) with d9x0|d9x0
            ·exfalso;linarith only[hg,high.eq,wax0,d6x2,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0,d8x0,d9x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.ha,h.cz,ut,yn,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x1,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,ut,yn,hg,high.eq,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.cz,ut,ay,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x3,d4x0,d6x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.cz,ut,ay,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x3,d4x0,d6x0]
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d2x1,d3x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d7x0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d1x4,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x0,d1x1,d2x2]
     ·exfalso;linarith only[ie,high.w2,d1x0,d1x1,d2x1]
     ·exfalso;linarith only[ie,high.w2,d1x0,d1x1,d2x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,ut,uv,av,ay,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,ut,uv,av,ay,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,un,ut,av,yn,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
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
theorem early73at200:MixRules62 .skip 16 ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,un,ezr,erz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hX,un,ezr,erz,z0x0]
  ·linarith only[h.q.hc,h.q.hX,un,ezr,erz,z0x0]
  ·linarith only[h.q.hc,h.q.hX,un,ezr,erz,z0x0]
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hK,ez,kwz,d1x0,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hK,z0x0,d0x0,d1x0,d2x0,d7x0]
          ·exfalso;linarith only[h.q.hv.1,ay,ez,az,d5x0,d6x0,d7x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,d5x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,ez,kz,z0x0,d0x0,d2x0,d8x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,z0x0,d1x0,d2x0,d5x0,d7x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,ez,kwz,d1x0,d2x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hK,ay,ez,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,ez,kwz,d1x0,d2x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,ez,kz,z0x0,d0x0,d2x0,d7x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,z0x0,d1x0,d2x0,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,z0x0,d1x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,z0x0,d1x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,z0x0,d1x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,z0x0,d1x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,z0x0,d1x0,d2x0,d3x1,d3x2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,uk,z0x0,d0x0,d1x0,d2x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,z0x0,d1x0,d1x3,d1x5,ve,d2x0]
     ·linarith only[h.q.hc,h.q.hX,kz,z0x0,d1x0,d1x5,ve,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,uv,cm,ie,gr,her,z0x0]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,uv,cm,ie,gr,her,z0x0]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,uv,cm,ie,ef,gr,her]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,uv,cm,ie,gr,her,hw,z0x0]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,uv,cm,ie,gr,her,hw,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,un,av,hg,ie,hs,hX,wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,uv,hg,ie,hs,hX,wax0,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,un,av,hg,ie,hs,wax0,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,uv,hg,ie,hs,wax0,wax2,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,un,av,hg,ie,hs,wax0,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,uv,hg,ie,hs,wax0,wax2,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,ur,ie,hs,rv,g0x0,wax1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.b0,h.so,un,av,cm,ie,hk,rv,xmu,g0x0,d0x0]
   ·linarith only[h.q.hi,h.q.hv.2,h.b0,h.so,uv,cm,ie,hs,rv,xmu,g0x0,d0x0]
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,un,av,hg,ie,high.eq,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (8) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,ie,g0x0,wax0,d0x0,d2x0,d3x0]
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d2x0,d3x2]
      ·rcases step53 r (14) with d3x0|d3x0
       ·exfalso;linarith only[h.q.ha,hg,high.eq,wax0,d2x0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,g0x0,wax0,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.so,g0x0,wax0,d1x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.b0,h.so,um,hg,ie,high.eq,wax0,d1x0,d2x0,d4x2]
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·exfalso;linarith only[h.q.hi,ie,hw,high.eq,g0x0,d1x0,d1x1,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (12) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (6) with d4x0|d4x0
        ·rcases step53 w (19) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hi,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·rcases step53 i (0) with d6x0|d6x0
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,wax0,d4x0,d5x0,d6x0]
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
            ·exfalso;linarith only[d3x0,d7x0,d8x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
             ·linarith only[h.q.hc,ay,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0,d6x0,d9x0]
             ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,d4x0,d9x0]
           ·linarith only[h.q.hc,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0]
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d4x0,d7x1]
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,wax0,d4x0,d7x2]
        ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,g0x0,wax0,wax2,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,um,hg,ie,high.eq,wax0,wax2,d1x0,d3x2]
     ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hi,ie,high.eq,g0x0,wax0,wax2,d1x1,d1x5,d2x0]
   ·rcases step53 r (10) with d0x0|d0x0
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 w (21) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d2x0,d5x0]
         ·linarith only[h.q.hc,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d4x0]
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d2x0,d3x2]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exfalso;linarith only[d3x0,d4x0,d5x0]
         ·rcases step53 k (10) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,ie,g0x0,wax0,wax1,d2x0,d3x0,d6x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d4x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·exfalso;linarith only[ay,d4x1,d5x0]
         ·rcases step53 k (10) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,ie,g0x0,wax0,wax1,d2x0,d3x0,d6x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,high.eq,g0x0,wax0,wax1,d1x0,d3x0,d4x1,d6x0]
        ·linarith only[h.q.hc,h.b0,h.so,hg,high.eq,wax0,wax1,d1x0,d2x0,d3x0,d4x2]
       ·rcases step53 r (12) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x0,d3x2,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,um,g0x0,wax0,wax1,d1x0,d4x0]
     ·rcases step53 r (12) with d2x0|d2x0
      ·exfalso;linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hi,ie,high.eq,g0x0,wax0,wax1,d1x0,d1x1,d1x5,d2x0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,av,ie,lm,high.eq,high.w2,g0x0,wax0,d0x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,ie,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,uv,ie,high.w2,high.w5,g0x0,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,av,ie,high.eq,high.w2,g0x0,g0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hX,h.q.hv.2,h.b0,h.so,un,av,ie,high.eq,g0x0,g0x1,d0x0]
   ·linarith only[h.q.he.1,h.b0,h.so,av,ie,high.eq,high.w2,g0x0,g0x1,d0x0,d0x2]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,uv,ie,high.w2,high.w5,g0x0,g0x1,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,av,cm,ie,high.eq,high.w2,g0x1]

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
theorem early73at46:MixRules62 .psi 16 ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ 157589:=by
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
   linarith only[h.q.hc,h.q.hi,h.q.hv.1,un,ut,ezr,erz,z0x0,z0x1,z0x3,d0x3]
  ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨d0x0,d0x1⟩:=mixZ
   linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,un,ut,ue,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,un,ut,ue,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,un,ut,ue,erz,z0x0,z0x1,d0x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,uk,ez,z0x1,d0x0,d0x2,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,uk,ez,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,uk,ez,kwz,z0x1,d0x0,d0x1]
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
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,ut,uk,cm,hg,z0x1,d0x1,d1x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,cm,hg,z0x0,z0x1,d0x1,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=jointFarOne73 mix z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,cm,hg,z0x0,z0x1,d1x2,d2x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,cm,ie,gr,her,z0x0,z0x2,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,ut,uv,cm,ie,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,ut,uv,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,ut,uv,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,un,ut,av,ue,hg,hs,lmu,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,un,ut,ue,hk,g0x0,wax0,wax2,d2x2,d3x0,d4x0]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,hs,g0x0,wax0,wax2,d0x0,d2x2,d3x0,d5x0,d7x0]
         ·rcases step53 k (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,hk,g0x0,wax0,wax2,d2x2,d3x0,d4x0,d5x0,d8x0]
        ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pole.1,re,hs,g0x0,wax0,wax2,d2x2,d3x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,uk,ur,hk,g0x0,wax0,wax2,d2x2,d3x0,d5x0,d5x1]
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,hk,g0x0,wax0,wax2,d0x0,d2x2,d3x0,d3x5,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,vr,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,hk,g0x0,wax0,wax2,d2x2,d3x0,d3x5,d5x0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,un,ut,av,ue,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,re,ut,av,cm,hs,lmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,um,ut,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ue,hs,g0x0,y2,y,d1x0,d2x1,d3x0,d4x0,d4x1]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x1,d3x0,d3x5,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,hk,g0x0,y2,y,d1x0,d2x1,d3x0,d3x5,vr,d4x0,d4x1]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,re,ut,ue,hs,rv,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,re,ut,ue,hs,rv,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1]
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
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,hg,high.eq,wax0,wax1,d0x1,d2x1,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,ut,av,hg,ie,la,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases step53 r (10) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases step53 w (21) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d4x0,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d5x0,d6x0,d6x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x0]
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0]
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,g0x0,wax0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,d4x1,d4x2,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,hg,high.eq,wax0,wax2,d0x2,d2x0,d3x0,d4x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,hg,high.eq,wax0,wax2,d0x2,d2x1,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,av,lm,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.ha,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,ut,hg,high.eq,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,ut,hg,high.eq,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d2x1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,av,lm,high.w5,g0x0,wax0,y7,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,av,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d3x0]
      ·rcases step53 k (17) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,ut,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d2x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,ut,hg,high.eq,eq7,y7,d0x1,d1x0,d2x0,d3x0]
      ·rcases step53 k (17) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,ut,hg,high.eq,eq7,y7,d0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,ut,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,ut,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,d0x1,d1x0,d1x1,d1x5]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,ut,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ut,av,la,high.eq,g0x0,g0x1,y,y2,d1x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ut,av,la,high.eq,g0x0,g0x1,y,y2,d1x0,d1x1]
    ·rcases step53 r (21) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,ut,av,lm,high.w2,g0x0,g0x1,y,y2,d1x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,d2x0,d4x0]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.pole.1,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d3x0,d4x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,um,lm,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d3x1,d3x2]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ut,av,la,high.eq,g0x0,g0x1,y,y2,d1x0]
    ·linarith only[h.q.he.2,h.b0,ut,av,lm,la,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,ut,av,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
