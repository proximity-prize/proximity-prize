import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FourthLowJet72
import ProximityPrize.SubmissionBinaryLower.FourthEnvelopeJet72
import ProximityPrize.SubmissionBinaryLower.FourthUpperJet72
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N1
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofF12863x330
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x239
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofF12863x361
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofF12863N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.FreshF12864
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At512x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.Price71
set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x182:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,kwz,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,t0,y0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,av,erz,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,hz.hw,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,hz.hw,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,hz.hw,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,hz.hw,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.cz,h.pay.pos,ut,uk,kz,tf,y0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uv,ez,tf,y0,d0x0,d0x1]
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
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,d1x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,g0x0,wax0,wax1,wax2,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,rv,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (116) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d1x0]
     ·linarith only[hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,g0x0,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases step53 p (373) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (106) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,lm,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,ut,av,ie,lm,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,ut,av,ie,lm,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 27000000
set_option maxRecDepth 7200
theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (short67:1000*x 1+1266*(2*x 4+x 5)≤314870000+1186*x 6) (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (boost0:0≤boost) (w:WitnessB72 .f P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,ffee,pricesB,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p0:=prices ⟨1435187905,1418135201,-1331614180,328356080,771644160,-498200764,-103206010,0,229413410,0,20000000,262491137,-544513445,2120,34649176,6146917,12915938⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have fresh0:=prices ⟨186878661,174679378,-164059230,38677442,96880393,-69617485,-9998628,0,31514509,32775786,2466274,37147963,-70269260,4741,4436303,0,1750803⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_0_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh0
  have fresh1:=prices ⟨183910287,175669361,-164995791,40731832,95596691,-136327923,-12792565,0,28379758,99453849,2480286,32488805,-67651025,66033,4314398,807123,1599071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  have fresh2:=prices ⟨183951573,175655592,-164982765,40908008,95409795,-136317204,-12548954,0,27762189,50,2480091,32553608,-67308317,20,4352937,946013,1568619⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_2_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh2
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have qfine128:=band.fine (by omega)
    have extra71x0:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x51gen71s0r0 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    have qfine128:=band.fine (by omega)
    have pmin72:128≤(P:ℚ):=by exact_mod_cast (show (128:ℤ)≤P by omega)
    linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,p1,qfine128,extra71x0,pmin72]
   ·rw[max_eq_right cut] at fee
    have qfine128:=band.fine (by omega)
    have extra71x0:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x51gen71s0r0 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    have qfine128:=band.fine (by omega)
    have pmin72:128≤(P:ℚ):=by exact_mod_cast (show (128:ℤ)≤P by omega)
    linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.p16,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,p1,qfine128,extra71x0,pmin72]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have cost70:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
     norm_num[Line53.total,Line53.offset] at cost70
     have qfine128:=band.fine (by omega)
     have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,-1147651343,22252393467,-21104726124,-1147659343,0,1864944459,5000,1601268140,13942260869,-12037470168,100,702463411,1641301515,143457266⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x170⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨10000003000,9790651988,-9398112841,2111823569,5564380600,-3751021171,-435316256,0,1805253344,120,139567346,10240736040,-4113875264,10,276279973,0,100291852⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x66y0r11⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     left;linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,band.xx,fee,pp,mn,p1,cost70,qfine128,extra71x0,extra71x1,extra71x2]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have cost70:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
     norm_num[Line53.total,Line53.offset] at cost70
     have qfine256:=band.fine256 (by omega)
     have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra72a89x0:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalF128At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at extra72a89x0
     left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,extra71x0,extra71x1,band.mn,extra72a89x0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have cost70:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p9ed7eb5a8b⟩
     norm_num[Line53.total,Line53.offset] at cost70
     have qfine512:=band.fine512 (by omega)
     left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,cost70,band.mn,qfine512]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have cost70:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
     norm_num[Line53.total,Line53.offset] at cost70
     left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,fee,p1,band.mn,cost70,hpp,fine2,band.xx]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine3:=band.fine2048 (by omega)
     left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,band.cc,band.xx,fee,p1,fresh1,band.mn,hpp,fine3]
   ·rw[max_eq_right cut] at fee
    rcases band.over128 lev hp with smallJ|bigY
    ·have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
     rcases levels with heq|heq|heq|heq|heq
     ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
      have cost70:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
      norm_num[Line53.total,Line53.offset] at cost70
      have extra72a111x0:=prices ⟨10000003000,9790651988,-9398112841,2211363646,5464840522,-7676203768,-649673666,0,1414141247,120,139567346,10083787296,-3851666190,10,282410783,95249003,81209208⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x136gen71br11 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a111x0
      have extra72a111x1:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
      norm_num[Line53.total,Line53.offset] at extra72a111x1
      have extra72a111x2:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
      norm_num[Line53.total,Line53.offset] at extra72a111x2
      left;linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,mn,db0,smallJ,hpp,cost70,extra72a111x0,extra72a111x1,extra72a111x2]
     ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
      have cost70:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at cost70
      have extra71x0:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalF128At256x65_1⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra72a117x0:=prices ⟨1000003000,979067899,-939808584,216165589,551470788,-767620377,-65547698,0,142798091,692101826,13957234,45806162,-389906026,100,29000696,9368458,8193462⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x117⟩
      norm_num[Line53.total,Line53.offset] at extra72a117x0
      have extra72a117x1:=prices ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x330⟩
      norm_num[Line53.total,Line53.offset] at extra72a117x1
      left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,smallJ,hpp,band.mn,extra72a117x0,extra72a117x1]
     ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
      have cost70:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at cost70
      have qfine512:=band.fine512 (by omega)
      have extra71x0:=prices ⟨1000003000,979067899,-939808584,214083219,553553158,-767620377,-65023847,0,141292295,857634504,13957234,1011887032,-389633812,100,28933054,10022723,8127981⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x100⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x223⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      have taxU72x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      norm_num[Line53.total,Line53.offset] at taxU72x0
      have taxU72x1:=prices ⟨26893981675,26893981675,-29999997000,5907655557,18570138087,-24477777644,-1902237604,0,4024781671,5000,544476655,871413285,-12635047128,100,992536122,510505875,237779700⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x370⟩
      norm_num[Line53.total,Line53.offset] at taxU72x1
      have taxU72x2:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashF512x68p9ed7eb5a8b⟩
      norm_num[Line53.total,Line53.offset] at taxU72x2
      have taxU72x3:=prices ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x1x60 hp⟩
      norm_num[Line53.total,Line53.offset] at taxU72x3
      by_cases unitFail72:341668128000 - 1100000 * x 1 - 20000 * back - 1433000 * x 4 - 1403000 * x 5 + 1346750 * x 6≤0
      ·exact .inl unitFail72
      right
      refine ⟨?_,?_,?_⟩
      ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,fee,p1,du0,cut,smallJ,hpp,qfine512,extra71x1,extra71x2,taxU72x0,unitFail72]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,smallJ,hpp,extra71x0,extra71x2,band.mn,taxU72x0,taxU72x1,taxU72x2,taxU72x3]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,smallJ,hpp,extra71x0,extra71x2,band.mn,taxU72x0,taxU72x1,taxU72x2]
     ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
      have cost70:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At1024x65_0⟩
      norm_num[Line53.total,Line53.offset] at cost70
      have qfine512:=band.fine512 (by omega)
      have extra72a132x0:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      norm_num[Line53.total,Line53.offset] at extra72a132x0
      have extra72a132x1:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashF1024x68p90f6fabd81⟩
      norm_num[Line53.total,Line53.offset] at extra72a132x1
      have extra72a132x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a132x2
      left;linarith only[b.tn,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.un,band.cc,band.xx,fee,dt0,hpp,cost70,band.mn,qfine512,extra72a132x0,extra72a132x1,extra72a132x2]
     ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
      have fine3:=band.fine2048 (by omega)
      left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,gate.short41b,band.cc,band.xx,fee,p1,fresh1,cut,band.mn,hpp,fine3]
    ·have qfine128:=band.fine (by omega)
     have extra72a136x0:=prices ⟨10000003000,9790651988,-9398112841,2211363646,5464840522,-7676203768,-649673666,0,1414141247,120,139567346,10083787296,-3851666190,10,282410783,95249003,81209208⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x136gen71br11 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a136x0
     left;linarith only[gate.wr72,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.bn,b.dn,b.tn,band.cc,band.xx,fee,pp,mn,p1,du0,bigY,qfine128,extra72a136x0]
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-340868128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
  refine ⟨?_,?_⟩
  ·have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine hp
    have paid70x0:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    have paid70x1:=prices ⟨20314805,30000,-71014182,2570308,50143562,-52706849,-3378860,0,6101705,161207508,2921775,19141498,-29212719,10000,1886313,3001562,422359⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128L70x1389x0⟩
    norm_num[Line53.total,Line53.offset] at paid70x1
    have paid70x2:=prices ⟨89762354,30000,-106792184,13265585,79443206,-92701770,-6206020,0,12101100,70289379,3917246,24099855,-49948094,10000,3877195,3724916,775752⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128L70x1430x0⟩
    norm_num[Line53.total,Line53.offset] at paid70x2
    have paid70x3:=prices ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p76ca51c093⟩
    norm_num[Line53.total,Line53.offset] at paid70x3
    have paid70x4:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
    norm_num[Line53.total,Line53.offset] at paid70x4
    have paid70x5:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
    norm_num[Line53.total,Line53.offset] at paid70x5
    have paid70x6:=prices ⟨150812399,3000,-113902045,22433125,69771079,-92188204,-7712379,0,16460954,244014011,2294062,5752358,-47338985,30175061,3267607,1784321,964047⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pe90c10bfa9⟩
    norm_num[Line53.total,Line53.offset] at paid70x6
    have lowF:x 15-2*x 19≤512 → ((x 15-2*x 19=256 ∧ joint≤1 ∧ (x 18-x 19)/2=0 ∧ cr≤0 ∧ xr≤0) ∨ (x 15-2*x 19=512 ∧ joint≤128 ∧ (x 18-x 19)/2=0 ∧ cr≤0)):=by
     intro hy
     rcases band.p128 heq with a|⟨e,t,cz,cc⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|e
     ·exact .inl a
     ·exact .inr ⟨e,(band.envelope128 heq).1 e,cz,cc⟩
     ·linarith only[hy,e]
     ·linarith only[hy,e]
     ·linarith only[hy,e]
     ·linarith only[hy,e]
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.price128 heq with hy|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2,e3⟩|⟨e0,e2,bnd⟩|e0
     ·rcases lowF hy with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩
      ·right;right;right;left;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e3,e4,band.cc,band.xx,band.mn,hpp]
      ·right;right;right;left;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e3,band.cc,band.mn,hpp]
     ·right;right;right;left;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;left;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;left;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;left;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;left;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;left;linarith only[b.tn,jo,b.n0,b.n1,b.n3,b.p8,b.p10,b.p15,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,band.cc,band.xx,u0,fee,jn,lm,gn,failure,paid70x4,paid70x1,e0,e2,e3,band.mn,hpp,b.p14,gm]
     ·rcases le_or_gt (x 15-2*x 19) 3840 with e1|e0b
      ·right;right;right;left;linarith only[jo,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,paid70x4,paid70x1,e1,e2,band.mn,hpp,b.p14]
      ·have bHigh:2*joint+1460≤x 15-2*x 19:=bnd.resolve_left (not_le.mpr e0b)
       right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,band.xx,pp,u0,fee,mn,p1,jn,lm,gn,gm,failure,paid70x4,paid70x1,paid70x2,bHigh,band.mn,hpp,b.n3,b.p14]
     ·have extra72a182x0:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
      norm_num[Line53.total,Line53.offset] at extra72a182x0
      have extra72a182x1:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
      norm_num[Line53.total,Line53.offset] at extra72a182x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,gn,failure,fine,paid70x4,e0,extra72a182x0,extra72a182x1]
    ·rw[max_eq_right cut] at fee
     have priceFee:=ffee rfl
     rw[max_eq_right cut,hpp] at priceFee
     have priceLocal0:=pricesB ⟨163546626821493293216352,147410199741559487829760,-173818297637381504397728,33726361942139622260920,107401450310528787863880,-141127812252668410124800,-11264609581603868014920,0,23946103462611695651345,221124992985159019014400,3318444931591603330560,-16583274311827816778240,-73180819405299881260320,0,5635731224575832977755,2798536191994014764450,1408076197700483501865⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F238r6144n369⟩
     norm_num[Line53.total,Line53.offset] at priceLocal0
     rcases band.price128 heq with hy|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2,e3⟩|⟨e0,e2,bnd⟩|e0
     ·rcases lowF hy with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩
      ·right;right;right;right;right;right
       by_contra! miss
       obtain ⟨noSeven,cross⟩:=miss
       linarith only[hpp,noSeven,b.p9,b.p14,b.p15,b.r3,b.r4,b.sn,b.ha,u0,priceFee,jn,lm,failureB,e0,e1,e3,e4,priceLocal0,cross]
      ·right;right;right;right;right;right
       by_contra! miss
       obtain ⟨noSeven,cross⟩:=miss
       linarith only[hpp,noSeven,b.p9,b.p14,b.p15,b.r3,b.r4,b.sn,b.ha,u0,band.xx,priceFee,jn,lm,failureB,e0,e1,e3,priceLocal0,cross]
     ·right;right;right;right;right;right
      by_contra! miss
      obtain ⟨noSeven,cross⟩:=miss
      linarith only[hpp,noSeven,b.p9,b.p15,b.r3,b.r4,b.sn,b.ha,u0,band.cc,band.xx,priceFee,mn,jn,lm,failureB,e0,e2,priceLocal0,cross]
     ·right;right;right;right;right;right
      by_contra! miss
      obtain ⟨noSeven,cross⟩:=miss
      linarith only[hpp,noSeven,b.p9,b.p15,b.r3,b.r4,b.sn,b.ha,u0,band.cc,band.xx,priceFee,jn,lm,failureB,e0,e1,e2,priceLocal0,cross]
     ·have extra71x0:=prices ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x158p0r5⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x1

      have extra72a215x0:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
      norm_num[Line53.total,Line53.offset] at extra72a215x0
      right;right;right;left
      linarith only[u0,ri,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,pp,mn,jn,lm,gn,failure,e0,e2,extra71x1,extra72a215x0]
     ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x0

      have extra72a219x0:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
      norm_num[Line53.total,Line53.offset] at extra72a219x0
      right;right;right;left
      linarith only[u0,ri,b.n1,b.n3,b.p8,b.p9,b.p13,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,e0,e1,e2,extra71x0,extra72a219x0]
     ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x0

      have extra72a223x0:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
      norm_num[Line53.total,Line53.offset] at extra72a223x0
      right;right;right;left
      linarith only[u0,ri,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,pp,mn,jn,lm,gn,failure,e0,e2,extra71x0,extra72a223x0]
     ·have extra71x0:=prices ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x158p0r5⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩
      norm_num[Line53.total,Line53.offset] at extra71x2

      have extra72a231x0:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
      norm_num[Line53.total,Line53.offset] at extra72a231x0
      right;right;right;left
      linarith only[u0,ri,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,e0,e2,e3,extra71x1,extra72a231x0]
     ·rcases le_or_gt (x 15-2*x 19) 3840 with e1|e0b
      ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩
       norm_num[Line53.total,Line53.offset] at extra71x1

       have extra72a238x0:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
       norm_num[Line53.total,Line53.offset] at extra72a238x0
       right;right;right;left
       linarith only[u0,ri,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,lm,gn,failure,hpp,e2,e1,extra71x0,extra72a238x0]
      ·have bHigh:2*joint+1460≤x 15-2*x 19:=bnd.resolve_left (not_le.mpr e0b)
       have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       have hx720:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
       norm_num[Line53.total,Line53.offset] at hx720
       have hx721:=prices ⟨40000003000,39961953943,-39999997000,7905604306,26821374522,-34726978427,-2640439040,0,5534909292,34610869473,872379563,2243617817,-18139819388,10,1450425309,812157269,330054885⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x294tsvr0⟩
       norm_num[Line53.total,Line53.offset] at hx721
       right;right;right;left
       linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.sn,b.ha,b.r4,band.cc,band.xx,fee,pp,mn,jn,lm,gn,gm,failure,paid70x3,paid70x4,bHigh,extra71x1,hx720,hx721]
     ·rcases (band.envelope128 heq).2.2 with tailSmall|env|env
      ·linarith only[e0,tailSmall]
      ·have priceLocal1:=pricesB ⟨654046688740339963139328,589426697161857858054272,-695068359065351941552640,135225626259897131988576,429116882873018994219424,-564342509132916126208000,-44313997356546019716640,0,94064847681990928187047,695068359065351941552640,13270646898172600217600,-65899093660357981919808,-293107202599833531369374,0,23269958572840065094904,11283292740475232350786,5539249669568252464580⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F301e0r6144g6⟩
       norm_num[Line53.total,Line53.offset] at priceLocal1
       right;right;right;right;right;right
       by_contra! miss
       obtain ⟨noSeven,cross⟩:=miss
       linarith only[hpp,noSeven,b.p9,b.p15,b.r3,b.r4,b.sn,b.ha,u0,band.cc,band.xx,priceFee,mn,jn,lm,failureB,e0,env,priceLocal1,cross]
      ·have priceLocal2:=pricesB ⟨654157775120768813797632,589341894171361579625088,-695068359065351941552640,135981316344622137780704,428356087391324104779296,-564337403735946242560000,-42778846305779723545760,0,90125835602092057524493,0,13272279758396780032000,-65028893817960356967232,-290215623092837178599546,0,23258884482672323145536,12253137171824640906934,5347355788222465443220⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F301e1r6144g6⟩
       norm_num[Line53.total,Line53.offset] at priceLocal2
       right;right;right;right;right;right
       by_contra! miss
       obtain ⟨noSeven,cross⟩:=miss
       linarith only[hpp,noSeven,b.p9,b.p14,b.p15,b.r3,b.r4,b.sn,b.ha,u0,band.cc,band.xx,priceFee,jn,lm,failureB,env,priceLocal2,cross]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have paid70x0:=prices ⟨2000030000,1643999641,-1999970000,461743088,1182929814,-1644665883,-146475438,0,320855956,10,32387089,208888559,-825161208,10000,55900878,17427601,18309430⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256L70x1480x1⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    have paid70x1:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
    norm_num[Line53.total,Line53.offset] at paid70x1
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p256 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|e0
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e1,e3,e4,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e1,e3,extra71x0,extra71x1]
     ·have extra72a274x0:=prices ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x312⟩
      norm_num[Line53.total,Line53.offset] at extra72a274x0
      right;right;right;left
      linarith only[gate.wr72,fit65.high,u0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r3,b.r6,band.cc,band.xx,band.zn,fee,jn,lm,gn,failure,hpp,e0,e1,extra72a274x0]
     ·have extra72a275x0:=prices ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x312⟩
      norm_num[Line53.total,Line53.offset] at extra72a275x0
      right;right;right;left
      linarith only[b.tn,gate.wr72,u0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.r3,b.r6,band.cc,band.xx,band.zn,fee,p1,jn,jt,lm,gn,failure,hpp,e0,e2,extra72a275x0]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e2,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x0,e0,e2,extra71x0,extra71x1]
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3,_⟩:=badF70
      have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,hpp,fine256,paid70x0,e0,extra71x0,extra71x1,no3]
    ·rw[max_eq_right cut] at fee
     rcases band.p256 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|e0
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      have hx720:=prices ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x312⟩
      norm_num[Line53.total,Line53.offset] at hx720
      have hx721:=prices ⟨10068064862,1407499202,-16184286548,631282750,11575313039,-12206595389,-611244823,0,1015828800,40000000120,548203406,986766321,-6910913823,10,615478432,718944077,76405602⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x359textrar2⟩
      norm_num[Line53.total,Line53.offset] at hx721
      right;right;right;right;left
      linarith only[u0,b.p9,b.p10,b.p14,b.p15,b.sn,b.ha,b.r4,fee,jn,jt,lm,gn,gm,failure,hpp,paid70x1,e0,e1,e3,e4,extra71x0,extra71x2,hx720,hx721]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2

      have extra72a312x0:=prices ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x312⟩
      norm_num[Line53.total,Line53.offset] at extra72a312x0
      right;right;right;left
      linarith only[u0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.xx,fee,jn,lm,gn,failure,hpp,e0,e1,e3,extra71x0,extra71x1,extra71x2,extra72a312x0]
     ·have extra72a313x0:=prices ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x312⟩
      norm_num[Line53.total,Line53.offset] at extra72a313x0
      right;right;right;left
      linarith only[gate.wr72,fit65.high,u0,b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.r3,band.cc,band.xx,fee,p1,jn,lm,gn,failure,hpp,e0,e1,band.mn,extra72a313x0]
     ·have extra72a314x0:=prices ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x312⟩
      norm_num[Line53.total,Line53.offset] at extra72a314x0
      right;right;right;left
      linarith only[b.tn,gate.wr72,u0,b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.ha,b.r3,band.cc,band.xx,fee,p1,jn,jt,lm,gn,failure,hpp,cut,e0,e2,band.mn,extra72a314x0]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2

      have extra72a322x0:=prices ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x330⟩
      norm_num[Line53.total,Line53.offset] at extra72a322x0
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,e0,e2,extra71x0,extra71x1,extra71x2,band.mn,extra72a322x0]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2

      have extra72a330x0:=prices ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x330⟩
      norm_num[Line53.total,Line53.offset] at extra72a330x0
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,e0,e2,extra71x0,extra71x1,extra71x2,band.mn,extra72a330x0]
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3,_⟩:=badF70
      have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      have qfine256:=band.fine256 (by omega)
      have extra72a339x0:=prices ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x330⟩
      norm_num[Line53.total,Line53.offset] at extra72a339x0
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,e0,extra71x0,extra71x1,extra71x2,band.mn,qfine256,extra72a339x0,no3]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have paid70x0:=prices ⟨330308591,260175610,-358389192,76160308,217995206,-294139514,-23957575,0,51482554,588284029,5968076,8931342,-151110234,45598077,11685848,4843979,2994697⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p04c170f886⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    have paid70x1:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
    norm_num[Line53.total,Line53.offset] at paid70x1
    have paid70x2:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p9ed7eb5a8b⟩
    norm_num[Line53.total,Line53.offset] at paid70x2
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p512 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|e0
     ·right;right;right;left;linarith only[jo,b.n3,b.p8,b.p10,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.range,fee,jn,lm,gn,failure,paid70x2,e0,e1,e2,e3,band.cc,band.xx,band.mn,hpp,b.n0,b.p14,gm]
     ·right;right;right;left;linarith only[jo,b.n3,b.p8,b.p10,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.range,fee,jn,lm,gn,failure,paid70x2,e0,e1,e2,e3,band.cc,band.xx,band.mn,hpp,b.n0,b.p14,gm]
     ·left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,u0,fee,p1,jn,lm,gn,gm,failure,band.mn,hpp,paid70x2,e0,e1,band.xx,b.p14]
     ·right;right;right;left;linarith only[jo,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.bn,b.tn,b.un,b.sn,b.ha,b.hm,b.r0,b.r6,fit65.range,band.cc,fee,jn,lm,gn,gm,failure,paid70x2,e0,e1,band.xx,band.mn,hpp,b.n0]
     ·have qfine512:=band.fine512 (by omega)
      right;left
      linarith only[b.tn,fit65.high,u0,b.n0,b.n1,b.p9,b.p13,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,fee,p1,jn,lm,gn,failure,hpp,paid70x2,e0,band.mn,qfine512]
    ·rw[max_eq_right cut] at fee
     rcases band.p512 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|e0
     ·have extra72a361x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      norm_num[Line53.total,Line53.offset] at extra72a361x0
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,fee,jn,lm,gn,failure,hpp,paid70x0,paid70x2,e0,e1,e3,e4,extra72a361x0]
     ·have extra72a362x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      norm_num[Line53.total,Line53.offset] at extra72a362x0
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.xx,fee,jn,lm,gn,failure,hpp,paid70x0,paid70x2,e0,e1,e3,extra72a362x0]
     ·right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.sn,b.ha,b.hm,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,band.mn,hpp,paid70x2,paid70x0,e0,e1,b.n3,b.p14]
     ·have qfine512:=band.fine512 (by omega)
      have extra71x0:=prices ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x223⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1

      have qfine512:=band.fine512 (by omega)
      have extra72a370x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      norm_num[Line53.total,Line53.offset] at extra72a370x0
      have extra72a370x1:=prices ⟨26893981675,26893981675,-29999997000,5907655557,18570138087,-24477777644,-1902237604,0,4024781671,5000,544476655,871413285,-12635047128,100,992536122,510505875,237779700⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x370⟩
      norm_num[Line53.total,Line53.offset] at extra72a370x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x2,e0,e1,qfine512,extra72a370x0,extra72a370x1]
     ·have qfine512:=band.fine512 (by omega)

      have qfine512:=band.fine512 (by omega)
      have extra72a373x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      norm_num[Line53.total,Line53.offset] at extra72a373x0
      have extra72a373x1:=prices ⟨26893981675,26893981675,-29999997000,5907655557,18570138087,-24477777644,-1902237604,0,4024781671,5000,544476655,871413285,-12635047128,100,992536122,510505875,237779700⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x370⟩
      norm_num[Line53.total,Line53.offset] at extra72a373x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x2,e0,qfine512,band.mn,extra72a373x0,extra72a373x1]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have paid70x0:=prices ⟨1481846933,987160488,-1382869081,308431379,826438033,-1134862392,-98321879,0,213407881,10,23112251,153464397,-573901893,10000,39576161,15632734,12290235⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024L70x1521x1⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    have paid70x1:=prices ⟨1482516838,986937068,-1382657717,307496525,827198958,-1134688463,-98966257,0,2000000020,2000000010,23109089,154114030,-574647185,9919,39495863,15182756,12370782⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024t69⟩
    norm_num[Line53.total,Line53.offset] at paid70x1
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p1024 heq with ⟨e0,e1,e2,e3,e4⟩|e0
     ·have extra71x0:=prices ⟨11531089173,30000003000,-29999997000,-1333246917,22480715911,-21147452994,-1333254917,0,2193752587,30000005000,1580890758,2355349723,-12086784487,30000000100,562662618,1612144097,166656924⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x239⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1

      have extra72a389x0:=prices ⟨19521337131,19580484245,-21861169270,4277161411,13560663989,-17837809400,-1398465390,0,2960301495,30000005000,396521403,593631317,-9229656991,30000000100,716985997,372491264,174808174⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x398⟩
      norm_num[Line53.total,Line53.offset] at extra72a389x0
      have extra72a389x1:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      norm_num[Line53.total,Line53.offset] at extra72a389x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p13,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,jn,lm,gn,failure,hpp,e0,e1,e3,e4,extra71x1,band.mn,extra72a389x0,extra72a389x1]
     ·have qfine512:=band.fine512 (by omega)
      have extra72a390x0:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      norm_num[Line53.total,Line53.offset] at extra72a390x0
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p1,jn,lm,gm,failure,hpp,paid70x0,e0,qfine512,extra72a390x0]
    ·rw[max_eq_right cut] at fee
     rcases band.p1024 heq with ⟨e0,e1,e2,e3,e4⟩|e0
     ·have extra71x0:=prices ⟨11531089173,30000003000,-29999997000,-1333246917,22480715911,-21147452994,-1333254917,0,2193752587,30000005000,1580890758,2355349723,-12086784487,30000000100,562662618,1612144097,166656924⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x239⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1

      have extra72a398x0:=prices ⟨19521337131,19580484245,-21861169270,4277161411,13560663989,-17837809400,-1398465390,0,2960301495,30000005000,396521403,593631317,-9229656991,30000000100,716985997,372491264,174808174⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x398⟩
      norm_num[Line53.total,Line53.offset] at extra72a398x0
      have extra72a398x1:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      norm_num[Line53.total,Line53.offset] at extra72a398x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,fee,jn,lm,gn,failure,hpp,cut,e0,e1,e3,e4,extra71x1,band.mn,extra72a398x0,extra72a398x1]
     ·have qfine512:=band.fine512 (by omega)
      have extra72a399x0:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      norm_num[Line53.total,Line53.offset] at extra72a399x0
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,p1,jn,lm,gm,failure,hpp,paid70x0,cut,e0,band.mn,qfine512,extra72a399x0]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have paid70x0:=prices ⟨2400030000,2069770608,-2399970000,547530629,1427598617,-1975122225,-171906574,0,2400000020,10,38399087,259148029,-997262084,9990,69299856,25140336,21488322⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF2048L70x1529x1⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.mass2048x69 heq with e0|e0
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3,_⟩:=badF70
      have extra72a411x0:=prices ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x411tr11 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a411x0
      linarith only[u0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,p1,jn,lm,gn,failure,hpp,fine2048,e0,band.mn,extra72a411x0,no3]
     ·left;linarith only[b.n0,b.n3,b.p9,b.p15,b.p17,b.sn,b.hb,b.ixn,b.r4,band.cc,band.xx,u0,fee,p1,fresh1,jn,ln,gn,gm,failure,band.mn,hpp,fine2048,paid70x0,e0,b.p14,lm]
    ·rw[max_eq_right cut] at fee
     rcases band.mass2048x69 heq with e0|e0
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3,_⟩:=badF70
      have extra72a417x0:=prices ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x411tr11 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a417x0
      have extra72a417x1:=prices ⟨40000003000,40000003000,-39999997000,-5380379045,40000000200,-34619620755,-5380379245,0,40000000000,120,2671229928,3999714577,-16267958749,10,1226883065,3786808896,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x417tr4 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra72a417x1
      linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,band.xx,fee,p1,jn,lm,gm,failure,hpp,fine2048,paid70x0,e0,band.mn,extra72a417x0,extra72a417x1,no3]
     ·left;linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.sn,b.hb,b.hm,band.cc,band.xx,u0,fee,p1,fresh1,jn,ln,gn,gm,failure,cut,band.mn,hpp,fine2048,paid70x0,e0,b.p14,lm]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,b.n3,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,b.n3,b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee,cut]
