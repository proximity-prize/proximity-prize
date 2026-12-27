import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem P128Price73x294m0:RulesB72 .p 128 ⟨38105312,38105312,-24986880,0,18236576,-18236576,-4504032,0,2407198,24986880,925248,0,-6981426,0,0,230308,1048417⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,re,un,ezr,erz,boost0,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,re,un,ezr,erz,boost0,z0x2,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.pay.pos,ut,ez,az,hz.hw,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.limit,h.pay.pos,ez,ezr,erz,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.limit,h.pay.pos,ez,ezr,erz,az,boost0,boost1,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,h.pay.pos,h.pay.floor,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.limit,h.pay.floor,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.limit,re,av,erz,az,boost0,z0x0,z0x1,d1x2,d1x3,d2x0]
     ·rcases step53 r (21) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.limit,ut,erz,boost0,z0x0,z0x1,d1x0,d2x0,d4x0]
       ·exfalso;linarith only[h.q.he.1,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (21) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.pay.floor,ut,ay,erz,az,boost0,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·rcases step53 a (44) with d5x0|d5x0
        ·rcases step53 p (138) with d6x0|d6x0
         ·rcases step53 k (31) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,ut,erz,boost0,z0x0,z0x1,d1x0,d2x0,d3x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.pay.floor,ut,erz,boost0,z0x0,z0x1,d1x0,d2x0,d3x0,d7x0]
         ·rcases step53 k (31) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,ut,erz,boost0,z0x0,z0x1,d1x0,d3x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.pay.floor,ut,ya,erz,boost0,z0x0,z0x1,d1x0,d2x0,d3x0,d4x0,d7x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.pay.floor,ut,ez,erz,boost0,z0x0,z0x1,d1x0,d3x0,d5x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,um,erz,boost0,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.limit,h.pay.pos,ut,erz,az,boost0,boost1,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.limit,h.pay.pos,ut,erz,az,boost0,boost1,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.limit,ut,erz,az,boost0,boost1,z0x0,z0x1,d1x2,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,h.oddLimit,yn,ez,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,h.pay.pos,ut,erz,az,boost0,boost1,z0x0,z0x1,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,h.pay.pos,h.pay.floor,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.limit,h.pay.pos,uv,rb,erz,boost0,boost1,z0x0,z0x1,d0x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.limit,ut,ezr,erz,boost0,boost1,z0x0,z0x1,d0x0,d1x3,d3x1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.limit,h.pay.pos,ut,ur,erz,boost0,boost1,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.limit,h.pay.pos,ut,av,erz,boost0,boost1,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.limit,h.pay.pos,ut,av,erz,boost0,boost1,z0x0,z0x1,d1x3,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.2,ezr,boost0,z0x0,z0x1,d0x0,d1x3,d2x1,ve,vr]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,ut,ez,ezr,boost0,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hX,ue,rb,ez,ezr,erz,boost0,boost1,z0x0,z0x1,d1x3,d2x1,vr]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,h.pay.pos,h.pay.floor,rb,ezr,erz,az,boost0,boost1,z0x0,z0x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.limit,h.pay.pos,ut,ez,az,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.limit,h.pay.pos,re,rb,ezr,erz,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.limit,h.pay.pos,re,rb,ezr,erz,az,boost0,boost1,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,h.limit,h.pay.pos,ez,ezr,boost0,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,h.pay.pos,h.pay.floor,ut,erz,az,boost0,boost1,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.limit,rb,ezr,erz,boost0,boost1,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hs,h.pay.pos,ut,erz,az,boost0,boost1,z0x0,z0x1,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,uv,rb,ez,ezr,boost0,boost1,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.limit,uv,ez,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,ezr,kwz,boost0,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,ez,kwz,boost0,boost1,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,uv,uk,ez,kwz,boost0,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.floor,ut,uv,av,hg,gr,boost0,boost1,z0x1]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,ut,uv,av,hg,gr,boost0,boost1,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,uv,av,hg,boost0,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,ie,hw,boost0,z0x0,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.b0,h.pay.floor,uv,cm,ie,ef,gr,her,hw,boost0,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,hs,boost0,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,hg,hs,rv,boost0,boost1,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,hs,boost0,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,hg,hs,rv,boost0,boost1,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,av,rb,hg,hs,boost0,boost1,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,hg,hs,rv,boost0,boost1,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.pay.pos,ur,cm,ie,hs,rv,boost0,g0x0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,hs,hX,boost0,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.b0,h.so,h.limit,h.pay.pos,h.pay.floor,av,cm,rb,hs,rv,boost0,boost1,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,la,high.eq,boost0,wax0,wax2,wax3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,ie,hw,high.eq,boost0,wax0,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,la,high.eq,boost0,wax0,wax1]
   ·rcases step53 r (102) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax2,wax3,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with d3x0|d3x0
       ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,cm,boost0,g0x0,wax0,wax2,wax3,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,cm,ie,boost0,g0x0,wax0,wax2,wax3,d2x0,d3x0]
      ·rcases step53 k (77) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax2,wax3,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,av,hg,high.eq,boost0,wax0,wax2,wax3,d1x0,d2x2,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.he.1,h.q.hi,h.pay.pos,av,cm,ie,boost0,g0x0,wax0,wax2,wax3,d1x1,d1x3,d2x0]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,av,hg,la,high.eq,boost0,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,cm,boost0,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hi,h.pay.pos,cm,ie,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,av,hg,high.eq,boost0,wax0,wax1,wax2,d1x0,d2x2]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,un,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,d1x3]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax2,d0x1]
    ·linarith only[h.q.hX,h.q.hi,h.pay.floor,av,cm,high.eq,high.w2,high.w5,boost0,g0x0,wax0,wax2,d0x1,d0x3]
    ·linarith only[h.q.hX,h.pay.floor,ut,cm,lm,lb,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax2,d0x1,d0x3]
    ·linarith only[h.q.hX,h.q.he.1,h.pay.pos,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,wax2,d0x3,d0x4]
    ·linarith only[h.q.hX,h.q.he.1,h.pay.pos,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,wax2,d0x3,d0x4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x1]
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·linarith only[h.q.hX,h.q.ha,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,d0x1,d0x2,d0x3,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[h.q.hX,h.q.he.1,h.q.hi,ut,cm,high.eq,boost0,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0]
       ·linarith only[h.q.hX,h.q.hi,av,cm,ie,high.eq,high.w2,boost0,g0x0,wax0,wax1,d0x3,d2x0,d2x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
       ·linarith only[h.q.hX,h.q.ha,h.pay.floor,av,cm,lb,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x1,d2x1]
       ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,av,lm,high.w2,high.w5,boost0,wax0,wax1,d0x1,d0x3,d3x0]
        ·linarith only[h.q.hX,h.q.hi,ut,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d2x0,d3x0]
       ·linarith only[h.q.hX,h.q.hi,ut,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,d0x0,d0x1,d2x1,d2x2,d2x3]
       ·rcases step53 e (0) with d3x0|d3x0
        ·exfalso;linarith only[h.q.hi,ie,d0x1,d3x0]
        ·rcases step53 p (1014) with d4x0|d4x0
         ·rcases step53 k (138) with d5x0|d5x0
          ·exfalso;linarith only[h.q.he.2,h.q.hv.2,lm,high.eq,g0x0,wax0,d0x1,d5x0]
          ·rcases step53 a (3) with d6x0|d6x0
           ·linarith only[h.q.hX,h.q.he.2,ut,cm,high.eq,boost0,g0x0,wax1,eq7,d0x0,d1x0,d2x3,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hX,ut,cm,high.eq,high.w5,boost0,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d6x0]
         ·rcases step53 a (2) with d5x0|d5x0
          ·linarith only[h.q.hX,h.q.he.2,h.q.hi,ut,cm,lm,high.eq,boost0,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d5x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,ut,cm,lm,high.eq,boost0,wax1,d0x0,d1x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,d0x3,d1x0,d1x1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.ha,av,cm,ie,lm,high.w5,boost0,g0x0,wax0,wax1,d0x3,d0x4]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,av,cm,high.w2,high.w5,boost0,g0x0,wax0,wax1,d0x3,d0x4]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax1,ge8,d0x1]
     ·linarith only[h.q.hX,h.q.hi,h.pay.floor,av,cm,high.eq,high.w2,high.w5,boost0,g0x0,wax1,ge8,d0x1,d0x3]
     ·linarith only[h.q.hX,h.q.hi,h.pay.floor,ut,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax1,ge8,d0x1,d0x3]
     ·linarith only[h.q.hX,h.q.he.1,h.pay.pos,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax1,ge8,d0x3,d0x4]
     ·linarith only[h.q.hX,h.q.he.1,h.pay.pos,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax1,ge8,d0x3,d0x4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,high.eq,high.w2,high.w5,boost0,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,high.eq,high.w5,boost0,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,av,lm,high.eq,high.w2,boost0,g0x0,g0x1,y,d0x0,d0x2]
   ·linarith only[h.q.hX,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,av,lm,high.w2,high.w5,boost0,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,la,high.eq,high.w2,high.w5,boost0,g0x1,y]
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem P256Price73x342m0:RulesB72 .p 256 ⟨34011568588247107126653562977125632,34011568588247107126653562977125632,-51382476219495947300932582589556480,0,38601095460492881271668481545608192,-38601095460492881271668481545608192,-8191853886757291884249182475465728,0,4260418553258822272613946179939394,0,1957116430684654393067891579589632,0,-16009594656826847957510876807162824,0,307277281711440230101097855982865,380838613072345607198063120251724,2272994948460675035918716003746032⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,re,un,ezr,erz,boost0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,re,un,ezr,erz,boost0,z0x1,z0x2,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.pay.pos,ut,ez,az,hz.hw,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,re,ut,ez,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,re,ut,ez,az,boost0,boost1,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,h.pay.pos,ez,ezr,boost0,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.limit,h.pay.floor,ezr,boost0,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,re,av,erz,boost0,z0x0,z0x1,d1x2,d1x3,d2x0]
     ·rcases step53 a (87) with d3x0|d3x0
      ·rcases step53 r (42) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,erz,boost0,z0x0,z0x1,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,ut,erz,boost0,z0x0,z0x1,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,h.pay.floor,ut,ez,erz,boost0,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,re,ezr,boost0,z0x0,z0x1,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,az,boost0,boost1,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,re,ut,erz,boost0,boost1,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,erz,boost0,boost1,z0x0,z0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.limit,re,ut,ez,ezr,boost0,boost1,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,ut,ez,az,boost0,boost1,z0x0,z0x1,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.limit,ezr,boost0,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.q.hs,h.limit,ut,erz,boost0,boost1,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,re,ut,ezr,boost0,boost1,z0x0,z0x1,d1x3,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,re,ut,ezr,erz,boost0,boost1,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,re,ut,av,erz,boost0,boost1,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,re,ut,av,erz,boost0,boost1,z0x0,z0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,boost0,z0x0,z0x1,d0x0,d1x0,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,ue,rb,ez,ezr,az,boost0,boost1,z0x0,z0x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.limit,h.pay.pos,ut,ez,az,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,re,ut,ez,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,re,ut,ez,az,boost0,boost1,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,h.pay.pos,ez,ezr,boost0,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.limit,h.pay.pos,ut,erz,hz.hw,boost0,boost1,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.limit,ut,ez,ezr,boost0,boost1,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.pay.pos,ut,erz,boost0,boost1,z0x0,z0x1,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.limit,ut,ez,boost0,boost1,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,um,ez,boost0,z0x0,z0x1,d0x0,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.pay.pos,ez,ezr,kwz,boost0,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.pay.pos,h.pay.floor,av,ue,ez,ezr,kwz,boost0,z0x0,z0x2]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,ut,uk,ez,kwz,boost0,z0x0,z0x1,d0x0,d1x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,boost0,z0x1,d0x0,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,z0x0,z0x1,d2x0,d3x1,d3x3,ve]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,ut,boost0,z0x1,d0x0,d1x0,d2x0,d2x1,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,h.pay.floor,ut,av,kz,boost0,z0x0,z0x1,d0x0,d2x1,ve]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,kwz,boost0,z0x1,d0x1,d1x0,d2x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[ut,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,uk,ez,kwz,boost0,boost1,z0x0,z0x1,d1x0,d1x2,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.pay.pos,uv,hg,lf,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,boost0,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,cm,gr,her,boost0,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.pay.pos,ut,ie,her,boost0,boost1,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 k (128) with d4x0|d4x0
       ·linarith only[h.q.hX,h.q.ha,h.b0,h.pay.pos,cm,ef,her,boost0,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,cm,her,boost0,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,av,ef,lf,boost0,boost1,z0x0,z0x1,z0x2,d0x0,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,z0x0,z0x1,z0x2,d0x0,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,h.pay.floor,av,ef,boost0,z0x0,z0x1,z0x2,d0x0,d3x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.pay.pos,av,hg,ef,boost0,z0x0,z0x1,z0x2,d0x0,d2x2,d3x0]
      ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,ut,uv,cm,boost0,boost1,z0x0,z0x1,z0x2,d0x0,d2x2,d3x0]
    ·rcases step53 r (257) with d2x0|d2x0
     ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,d2x0,d4x0]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,boost0,z0x0,z0x1,z0x2,d1x1,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.pay.pos,av,ef,lf,boost0,boost1,z0x0,z0x1,z0x2,d0x0,d1x1,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,z0x0,z0x1,z0x2,d0x0,d1x1,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.pay.pos,h.pay.floor,av,ef,boost0,z0x0,z0x1,z0x2,d0x0,d1x1,d3x0,d3x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.pay.pos,h.pay.floor,uv,av,cm,gr,her,hw,boost0,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,hs,boost0,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,hg,hs,boost0,boost1,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,hs,boost0,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,hg,hs,rv,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,hs,boost0,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.pay.pos,h.pay.floor,ut,av,hg,hs,rv,boost0,boost1,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.limit,h.pay.pos,h.oddLimit,av,yn,cm,rb,hs,boost0,boost1,lmu,xmu,g0x0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.q.he.2,h.q.hs,h.pay.pos,h.pay.floor,ut,av,cm,hs,rv,boost0,boost1,g0x0,wax0,wax1,wax2,d0x0,d3x0]
       ·rcases step53 k (0) with d4x0|d4x0
        ·linarith only[h.q.hs,h.b0,h.so,h.pay.pos,re,cm,ie,hk,boost0,g0x0,wax0,wax1,wax2,d2x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,ue,cm,hk,boost0,g0x0,wax0,wax1,wax2,d1x0,d4x0]
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.q.he.2,h.q.hs,h.pay.pos,h.pay.floor,ut,av,cm,hs,rv,boost0,boost1,g0x0,wax0,wax1,wax2,d0x0,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exfalso;linarith only[d2x1,d4x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.pay.pos,av,uk,cm,hk,boost0,boost1,g0x0,wax1,wax2,d1x0,d2x3,d3x0,d4x1]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,hs,rv,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,vr,d3x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,hk,boost0,g0x0,wax1,wax2,d1x1,d2x0,d3x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,h.q.ha,h.pay.pos,um,cm,hs,hL,hX,boost0,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.b0,h.so,h.limit,h.pay.pos,h.pay.floor,ut,av,cm,hs,rv,boost0,boost1,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.pay.pos,av,hg,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases step53 r (255) with d0x0|d0x0
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,av,hg,hw,high.eq,boost0,wax0,wax1,wax2,d2x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d1x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (101) with d0x0|d0x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.pay.pos,la,high.eq,boost0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,high.eq,boost0,wax0,wax1,wax2,wax3,d2x2]
     ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,av,cm,ie,high.eq,boost0,g0x0,wax1,wax2,wax3,d1x1,d2x0]
   ·rcases step53 r (178) with d0x0|d0x0
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 r (179) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,av,hg,la,high.eq,boost0,wax0,wax1,wax2,d3x0,d4x0]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,cm,boost0,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0]
       ·rcases step53 k (165) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d4x0]
        ·linarith only[h.q.hL,h.q.he.2,h.pay.pos,cm,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,high.eq,boost0,wax0,wax1,wax2,d1x0,d2x2]
     ·rcases step53 r (180) with d2x0|d2x0
      ·exfalso;linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.pay.pos,ut,cm,high.eq,boost0,g0x0,wax1,wax2,d1x1,d1x4,d2x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.floor,av,cm,lm,high.eq,boost0,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,um,cm,lm,high.eq,boost0,boost1,g0x0,wax0,wax1,d0x1]
     ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,av,high.eq,high.w2,boost0,wax0,wax1,d0x1,d0x3,d1x0]
      ·rcases step53 p (2078) with d2x0|d2x0
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,ut,cm,ie,high.eq,boost0,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d2x0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases step53 a (0) with d4x0|d4x0
         ·linarith only[h.q.hL,h.q.hX,ut,cm,high.eq,boost0,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0]
         ·rcases step53 k (277) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,ut,cm,high.eq,boost0,wax0,wax1,d0x0,d0x2,d2x0,d3x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,ut,high.eq,boost0,wax1,eq7,d0x0,d0x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,ut,cm,ie,high.eq,boost0,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x0,d3x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,av,cm,lm,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x1,d2x1]
       ·rcases step53 b (0) with d3x0|d3x0
        ·rcases step53 i (0) with d4x0|d4x0
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,ut,cm,lm,high.eq,boost0,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0,d4x0]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.2,d0x1,d4x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.2,h.bi,d0x1,d3x0]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,ut,cm,high.eq,boost0,g0x0,wax0,wax1,d0x0,d0x1,d2x1,d2x2,d2x3]
       ·rcases step53 a (3) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,ut,lm,high.eq,boost0,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d4x0]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,ut,cm,ie,high.eq,boost0,g0x0,wax0,wax1,d0x0,d2x3,d3x0,d4x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
         ·exfalso;linarith only[ay,d3x0,d4x0]
         ·rcases step53 b (0) with d5x0|d5x0
          ·rcases step53 i (0) with d6x0|d6x0
           ·linarith only[h.q.hL,h.q.hX,h.q.he.2,ut,ya,cm,high.eq,high.w5,boost0,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d4x0,d6x0]
           ·exfalso;linarith only[h.q.he.2,d0x1,d1x0,d6x0]
          ·exfalso;linarith only[h.q.he.2,h.bi,d0x1,d1x0,d5x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,ut,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,av,cm,ie,lm,high.w5,boost0,g0x0,wax0,wax1,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,ut,cm,ie,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x3,d0x4]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,um,cm,lm,high.eq,boost0,boost1,g0x0,wax1,ge8,d0x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,av,cm,high.eq,boost0,g0x0,wax1,ge8,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,um,av,cm,lm,high.w5,boost0,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,av,cm,ie,lm,high.w5,boost0,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,ut,cm,ie,lm,high.w2,high.w5,boost0,boost1,g0x0,wax1,ge8,d0x3,d0x4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.pay.pos,h.pay.floor,av,la,high.eq,high.w2,high.w5,boost0,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,av,la,high.eq,high.w2,boost0,g0x0,g0x1,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (255) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.pay.pos,av,lm,high.w5,boost0,g0x0,g0x1,y,d0x1,d0x2,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.b0,h.pay.pos,un,av,la,high.eq,high.w2,boost1,g0x1,y,d0x0,d0x1,d0x2,d2x0,d4x1,d5x0]
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,av,d4x0,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.b0,h.pay.pos,un,av,la,high.eq,high.w2,boost1,g0x1,y,d0x0,d0x1,d0x2,d2x0,d5x1,d6x0]
        ·rcases step53 r (512) with d6x0|d6x0
         ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,cm,lm,boost0,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hi,h.pay.pos,cm,high.eq,boost0,g0x0,y,d0x1,d0x2,d1x0,d2x0,d3x0,d5x2,d6x0]
        ·rcases step53 k (512) with d6x0|d6x0
         ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,ut,boost0,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d5x0,d5x1,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,cm,boost0,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d6x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,ie,lm,g0x0,d0x0,d4x0,d5x1]
        ·linarith only[h.q.he.1,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,lm,boost0,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d5x0,d5x1]
       ·linarith only[h.q.he.2,h.pay.pos,h.pay.floor,ut,high.eq,boost0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d4x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,high.eq,boost0,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d4x0,d4x1]
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.2,h.pay.pos,av,lm,high.w5,boost0,g0x0,g0x1,y,d0x1,d0x2,d3x2,d4x0]
       ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,uv,high.w2,boost0,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x2,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (256) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.pay.pos,av,high.eq,high.w2,boost0,g0x0,g0x1,y,d0x1,d0x2,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hv.2,h.pay.pos,h.pay.floor,av,high.eq,high.w2,boost0,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d2x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.floor,av,lm,high.w5,boost0,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hs,h.pay.pos,h.pay.floor,av,cm,high.eq,high.w2,high.w5,boost0,g0x1,y]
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem P512Price73x352m0:RulesB72 .p 512 ⟨27461692394263833887684802983152640,19059422861714085076456213544384512,-29282596235206324824694159578951680,4828002149899691636155149266345964,18535616933269201234833700438086676,-23363619083168892870988849704432640,-5189048313232681334246113886893076,0,27932710433035900303461979761602128,0,667328431001825995029379327559680,0,-8970891999464022994424227309795114,0,370399795973683835001675941359381,699615120046944930176589669786122,898407909238075477314625755833204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,re,ezr,erz,boost0,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,re,ezr,erz,boost0,z0x0,z0x1,z0x2,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.limit,h.pay.pos,ut,ez,az,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.limit,ut,ez,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.limit,ut,ez,az,boost0,boost1,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.limit,h.pay.pos,ez,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.limit,h.pay.pos,ez,ezr,erz,boost0,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,re,ut,ez,erz,boost0,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,erz,boost0,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.limit,re,un,ezr,erz,boost0,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,re,ut,erz,hz.hw,boost0,z0x0,z0x1,d1x0,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,boost0,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.limit,re,ut,erz,hz.hw,boost0,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ezr,boost0,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.limit,re,un,ezr,az,boost0,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.limit,ut,ez,erz,boost0,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.limit,re,ezr,erz,boost0,z0x0,z0x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ez,ezr,erz,hz.hw,boost0,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,boost0,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,boost0,z0x0,z0x1,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ez,ezr,erz,boost0,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ezr,erz,hz.hw,boost0,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,erz,boost0,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,ezr,erz,boost0,z0x0,z0x1,d1x3,d3x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ut,erz,boost0,z0x0,z0x1,d1x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,re,ut,erz,hz.hw,boost0,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,re,ezr,erz,boost0,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.limit,re,ut,erz,hz.hw,boost0,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,re,ezr,erz,boost0,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.limit,re,ut,erz,hz.hw,boost0,z0x0,z0x1,d1x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.so,h.limit,h.pay.pos,av,ez,boost0,z0x0,z0x1,d0x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,av,erz,boost0,z0x0,z0x1,d1x3,d2x1,vr,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,av,erz,boost0,z0x0,z0x1,d1x3,d2x1,ve,vr,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,av,erz,boost0,z0x0,z0x1,d1x3,d2x1,ve,vr,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,av,erz,boost0,z0x0,z0x1,d1x3,d2x1,ve,vr,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,av,erz,boost0,z0x0,z0x1,d1x3,d2x1,ve,vr,d3x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.limit,ue,ezr,erz,boost0,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,erz,boost0,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ut,ez,erz,boost0,z0x0,z0x1,d1x0,d1x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.limit,re,ezr,erz,boost0,z0x0,z0x1,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,re,ut,erz,hz.hw,boost0,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,re,ezr,erz,boost0,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.limit,re,ut,erz,hz.hw,boost0,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,re,ezr,erz,boost0,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.limit,re,ut,erz,hz.hw,boost0,z0x0,z0x1,d1x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,ezr,boost0,z0x0,z0x1,d0x0,d1x3,d2x1,ve,vr]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.limit,h.pay.pos,ut,rb,ez,ezr,az,boost0,boost1,z0x0,z0x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.limit,h.pay.pos,ut,ez,az,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.limit,h.pay.pos,ut,ez,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.limit,h.pay.pos,ut,ez,az,boost0,boost1,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.limit,h.pay.pos,ez,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.limit,ut,ez,erz,az,boost0,boost1,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.limit,re,ezr,az,boost0,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,h.pay.pos,ut,ez,erz,az,boost0,boost1,z0x0,z0x1,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,h.pay.pos,rb,ez,ezr,erz,boost0,boost1,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,h.pay.pos,rb,ez,ezr,erz,boost0,boost1,z0x0,z0x1,d0x0,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.floor,ut,av,ez,kwz,boost0,boost1,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,rb,ez,ezr,kwz,boost0,boost1,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,ut,uv,ez,kwz,boost0,boost1,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.pay.pos,h.pay.floor,uv,hg,boost0,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pos,av,hg,lf,boost0,boost1,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,ut,uv,av,cm,her,boost0,boost1,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.limit,h.pay.floor,av,hg,boost0,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases step53 k (256) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hX,h.bi,h.pay.pos,av,cm,ie,ef,her,boost0,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,cm,her,boost0,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,hg,hw,d0x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,ut,uv,av,cm,boost0,boost1,z0x0,z0x1,z0x2,d3x0]
    ·rcases step53 r (513) with d2x0|d2x0
     ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,av,cm,boost0,z0x0,z0x1,z0x2,d1x1,d3x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,uv,av,cm,ef,her,hw,boost0,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pos,av,rb,hg,hs,boost0,boost1,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.floor,ut,av,hg,hs,boost0,boost1,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pos,av,rb,hg,hs,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.floor,ut,av,hg,hs,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.pay.pos,av,hg,hs,boost0,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.bi,h.limit,h.pay.pos,uv,av,hg,hs,rv,boost0,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hs,h.bi,h.limit,h.pay.pos,av,cm,rb,hs,boost0,boost1,lmu,xmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.floor,cm,ie,hk,boost0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·rcases step53 k (0) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,re,uk,cm,hk,boost0,wax0,wax1,wax2,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,re,cm,hk,boost0,wax0,wax1,wax2,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ue,cm,hk,boost0,wax0,wax1,wax2,d1x0,d4x0]
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.pay.floor,uv,cm,hk,boost0,wax0,wax1,wax2,d0x0,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exfalso;linarith only[d2x1,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,av,uk,cm,hk,boost0,boost1,wax1,wax2,d1x0,d2x0,d2x3,d3x0,d4x1]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,uv,cm,ie,hk,boost0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,vr,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.floor,av,cm,hs,boost0,wax0,wax1,wax2,d1x1,d3x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.bi,h.pay.pos,av,cm,hs,hL,hX,boost0,g0x0,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.limit,h.pay.pos,h.pay.floor,av,cm,hs,hL,rv,boost0,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.so,h.pay.pos,av,hg,la,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.so,h.pay.pos,av,hg,hw,high.eq,boost0,wax0,wax1,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (511) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (255) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,hw,boost0,g0x0,wax0,wax1,wax2,d0x0,d2x0]
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,la,high.eq,boost0,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.pay.pos,av,hg,la,high.eq,boost0,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,cm,boost0,wax0,wax1,wax2,wax3,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.floor,av,hg,high.eq,boost0,wax0,wax1,wax2,wax3,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,av,ie,high.eq,boost0,wax0,wax1,wax2,d1x0,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,cm,boost0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.pay.floor,av,cm,ie,la,high.eq,boost0,wax0,wax1,wax2,d2x1,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.floor,av,hg,high.eq,boost0,wax0,wax1,wax2,d0x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,av,cm,lm,la,high.w5,boost0,boost1,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.pay.pos,av,cm,high.eq,high.w2,boost0,wax0,wax1,wax2,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.pay.pos,ut,cm,lm,high.w2,high.w5,boost0,boost1,wax0,wax1,wax2,d0x1,d0x3]
    ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,av,cm,lm,high.w5,boost0,wax0,wax1,wax2,d0x3,d0x4]
    ·linarith only[h.q.hX,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,re,av,cm,lm,high.w5,boost0,wax0,wax1,wax2,d0x3,d0x4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,av,cm,lm,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x1]
     ·rcases step53 p (4213) with d1x0|d1x0
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,av,cm,ie,high.eq,boost0,g0x0,wax0,wax1,d0x2,d0x3,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,un,av,cm,lm,high.eq,high.w2,boost0,wax0,wax1,d0x2,d1x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,ut,cm,lm,high.eq,boost0,wax0,wax1,d0x0,d0x1,d0x3,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,av,cm,high.eq,high.w2,boost0,wax0,wax1,d0x1,d0x3,d1x0,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,av,cm,ie,lm,high.w5,boost0,g0x0,wax0,wax1,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,d0x3,d0x4]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,av,cm,lm,la,high.w5,boost0,boost1,wax1,ge8,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.pay.pos,av,cm,high.eq,high.w2,boost0,wax1,ge8,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pos,ut,cm,lm,high.w2,high.w5,boost0,boost1,wax1,ge8,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,re,av,cm,lm,high.w5,boost0,wax1,ge8,d0x3,d0x4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,av,cm,lm,high.w5,boost0,wax1,ge8,d0x3,d0x4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,av,la,high.eq,high.w2,high.w5,boost0,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pos,h.pay.floor,ut,av,lm,la,high.eq,high.w2,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,av,cm,la,high.eq,high.w2,high.w5,boost0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
