import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section ProofsLocalPay71ScoreCaseP32x60x828p2r0
set_option linter.all false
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseP32x60x828p2r0:Rules53 .p 32 ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩:=by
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
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,re,un,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d2x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,re,un,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d1x0,d2x0,d3x0]
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,ez,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,un,ut,ez,kwz,z0x1,d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,uk,ez,z0x1,d0x0,d1x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·rcases step53 k (-1) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,z0x1,d0x0,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,z0x0,z0x1,d0x0,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ez,z0x1,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,kwz,z0x1,d0x0,d1x0,d2x0,d5x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,d5x0,d7x0]
          ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ez,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,z0x0,z0x1,d1x0,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x0,d1x3,d1x5,ve,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,kz,z0x0,z0x1,d1x0,d1x5,ve,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,her,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,ef,gr,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hr,h.bi,h.so,h.cz,re,un,ut,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,ie,hk,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,ie,hk,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·rcases step53 r (25) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,wax3,d1x0,d1x1,d1x5]
   ·rcases step53 r (22) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,av,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[ay,d2x1,d3x0]
       ·rcases step53 k (20) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,d0x0,d4x0]
        ·rcases step53 r (23) with d5x0|d5x0
         ·exfalso;linarith only[hg,high.eq,wax0,d2x1,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,d1x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d2x2]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.bi,h.so,h.cz,un,ut,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,ie,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseP32x60x828p2r0

section ProofsLocalP64At128x65
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalP64At128x65
