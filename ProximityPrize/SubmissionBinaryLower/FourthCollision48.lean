import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.UnitTickets72x0
import ProximityPrize.SubmissionBinaryLower.UnitTickets72x3
import ProximityPrize.SubmissionBinaryLower.UnitTickets72x6
import ProximityPrize.SubmissionBinaryLower.UnitTickets72x9
import ProximityPrize.SubmissionBinaryLower.UnitTickets72x12
import ProximityPrize.SubmissionBinaryLower.PriceCaseG32y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseP32y60
import ProximityPrize.SubmissionBinaryLower.PriceProofF3263
import ProximityPrize.SubmissionBinaryLower.PriceProofE3263
import ProximityPrize.SubmissionBinaryLower.PriceProofP6463
import ProximityPrize.SubmissionBinaryLower.PriceProofG12863
import ProximityPrize.SubmissionBinaryLower.PriceProofG25663
import ProximityPrize.SubmissionBinaryLower.PriceProofF12863
import ProximityPrize.SubmissionBinaryLower.PriceProofF6463
import ProximityPrize.SubmissionBinaryLower.PriceProofA3263
import ProximityPrize.SubmissionBinaryLower.PriceProofE6463
import ProximityPrize.SubmissionBinaryLower.PriceProofA6463
import ProximityPrize.SubmissionBinaryLower.PriceEarly65
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.GapSignal63
set_option Elab.async false

section
set_option linter.all false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71H16PassP367x217q0:Rules53 .p 16 ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ezr,kz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,yn,ezr,kz,z0x0,z0x1,z0x3,z0x4]
  ·rcases h.zero67 with d0x0|d0x0|d0x0|⟨d0x0,d0x1⟩|d0x0|d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,un,yn,ezr,erz,hz.hw,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,h.pay.floor,un,ay,ezr,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ur,yn,ay,erz,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,yn,ezr,erz,hz.hw,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,yn,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,yn,ay,ezr,erz,hz.hw,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,yn,ay,ezr,erz,hz.hw,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,un,yn,ezr,erz,hz.hw,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,yn,rb,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,yn,kz,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ut,uk,yn,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,yn,kz,z0x0,z0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,uk,ay,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ay,cm,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ay,cm,hg,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ef,her,z0x0,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ay,cm,hg,ef,z0x1,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,uv,av,ay,her,hw,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ef,hw,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ef,hw,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ef,hw,z0x1,d0x0,d1x0,d1x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ay,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ay,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ay,hg,hk,wax0,wax1,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ue,yn,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,hk,hL,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,yn,cm,hs,rv,lmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax1,d1x1,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 r (12) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d2x0]
      ·rcases step53 w (19) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax1,wax3,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax1,wax3,d1x1,d1x2]
   ·rcases step53 r (10) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (21) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d4x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0,d4x0,d4x1]
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,g0x0,wax0,d2x0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,d3x1,d3x2,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,hg,high.eq,wax0,wax2,d1x0,d2x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax2,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,av,yn,ay,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,av,yn,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d1x0,d1x1]
      ·rcases step53 k (17) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.cz,ut,yn,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1,d1x2,d1x3,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,yn,high.eq,g0x0,wax1,eq7,d0x0,d1x0,d1x3,d2x0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,yn,high.eq,g0x0,wax1,eq7,d0x0,d1x0,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1,d1x3]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d0x4,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x5,d1x3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,av,yn,ay,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,lm,la,high.eq,g0x0,g0x1,y,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.floor,ut,av,yn,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,cm,lm,la,high.eq,high.w2,g0x1,y]
theorem payP367:Rules53 .p 16 ⟨278412983,275743634,-282665429,100000200,118268338,-57475176,-71822490,5514864,17966444,50,0,17707885,-57733685,15812170,5450237,3166738,4405429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,ut,ur,yn,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,ut,ur,yn,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,yn,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,ut,ur,yn,erz,hz.hw,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,yn,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uk,yn,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,ut,uk,yn,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uk,yn,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,ut,uk,yn,cm,ie,gr,her,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,ay,cm,ie,gr,her,z0x1,z0x2]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,ay,cm,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,av,yn,ay,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,ay,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,ay,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,ay,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,re,ut,ur,yn,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,re,ut,ue,yn,cm,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases step53 k (8) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,ut,av,ay,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.so,h.cz,ut,av,yn,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,hg,high.eq,wax0,wax1,d2x0,d2x1,d2x5]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases step53 r (12) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 w (19) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,hg,high.eq,wax0,wax1,wax2,wax3,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,yn,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,ay,hg,high.eq,wax0,wax1,wax2,wax3,d2x1,d2x2]
   ·rcases step53 r (10) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (21) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x0,d4x0,d4x1]
      ·rcases step53 k (9) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d2x0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·linarith only[h.q.he.2,wax0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,ay,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,yn,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,av,yn,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases step53 r (10) with d4x0|d4x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,yn,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,yn,high.eq,g0x0,wax1,eq7,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1,d2x0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,yn,high.eq,g0x0,wax1,eq7,d0x0,d1x0,d2x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d1x3,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d4x0]
        ·rcases step53 r (11) with d4x0|d4x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1,d2x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d1x3,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d4x0]
        ·rcases step53 r (11) with d4x0|d4x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1,d2x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,ay,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,yn,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,av,yn,lm,la,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,yn,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passP367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨278412983,275743634,-282665429,100000200,118268338,-57475176,-71822490,5514864,17966444,50,0,17707885,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP367⟩
 norm_num[Line53.total,Line53.offset] at row
 have pp72:=prices ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71H16PassP367x217q0⟩
 norm_num[Line53.total,Line53.offset] at pp72
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[b.tn,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.dn,b.un,b.ht,b.r0,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p10,b.cor,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,gate.cross13,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3; left
   linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit.high,fit.area,fit.range,fit.volume,gate.cross15,mn,cap,band.cc,sig,fee,pp72]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·have pp:=prices ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71H16PassP367x217q0⟩
    norm_num[Line53.total,Line53.offset] at pp
    right;right;left;linarith only[b.n3,b.p8,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,fit.range,fit.volume,gate.short41b,gate.cross15,band.cap,band.cc,fee,h1,h4,h5,h7,pp]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[b.tn,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,gate.cross13,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3; left
   linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit.high,fit.area,fit.range,fit.volume,gate.cross15,mn,cap,band.cc,sig,fee,pp72]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·have pp:=prices ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71H16PassP367x217q0⟩
    norm_num[Line53.total,Line53.offset] at pp
    right;right;left;linarith only[b.n3,b.p14,b.p15,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,fit.range,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,sig,h1,h4,h5,h6,h7,pp]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

section
set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payExtraF72:Rules53 .f 16 ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,y0]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,un,av,ezr,erz,hz.hw,t0,y0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,h.pay.floor,ut,rb,ez,ezr,t0,y0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,t0,y0,d0x2,d0x3]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ue,ay,ezr,erz,t0,y0,d0x3,d2x0]
     ·rcases step53 k (4) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.oddLimit,ut,ez,erz,t0,y0,d0x0,d2x0,d3x0]
      ·rcases step53 a (2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ezr,y0,d0x3,d1x0,d2x0,d3x0,d4x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,un,ez,ezr,y0,d1x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,y0,d0x0,d0x3,d1x0,d3x0,d5x0]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,un,ezr,erz,t0,y0,d0x3,d1x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases step53 k (4) with d2x0|d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ay,ezr,erz,t0,y0,d0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.oddLimit,ut,ez,erz,t0,y0,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,ez,ezr,erz,y0,d0x3,d1x0,d2x0]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,un,ezr,erz,t0,y0,d0x3,d1x0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,tf,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,y0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,y0,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,y0,d0x0,d1x0,d2x0,d3x0,d3x1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,d0x0,d1x0,d2x0,d2x5,ve]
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
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,ef,gr,her,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,hs,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,g0x0,wax1,wax3,d1x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hs,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,cm,hs,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hs,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hs,lmu,y,d0x0,d1x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,uk,ur,hs,y,d1x0,d1x1,d2x0,d3x0,d3x1]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,y,d1x0,d1x1,d2x0,d2x5,vr,d3x0,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,lmu,y,d0x0,d1x1]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (11) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0,d1x0,d2x0]
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (9) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d3x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,hg,lm,d0x0,d1x0,d4x2]
     ·linarith only[h.q.he.1,d0x0,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·linarith only[h.q.he.2,d0x0,d3x0]
       ·rcases step53 k (10) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d2x1,d2x2]
     ·rcases step53 r (12) with d2x0|d2x0
      ·linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d1x0,d1x1,d1x5,d2x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.ha,hg,high.eq,d1x1,d2x0,d3x0]
       ·rcases step53 k (13) with d4x0|d4x0
        ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d3x0,d4x0]
        ·rcases step53 p (34) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x2,d1x3,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0,d3x0,d4x0,d5x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·rcases step53 p (34) with d3x0|d3x0
       ·rcases step53 a (0) with d4x0|d4x0
        ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d0x0,d1x2,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d0x4,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,d1x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]

theorem payF367:Rules53 .f 16 ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,yn,ya,cm,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,cm,ie,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,ue,cm,hs,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,y,d1x0,d1x1,d2x0,d3x0,d3x1]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x5,vr,d3x0,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu,y,d0x0,d1x1]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0,d1x0]
     ·rcases step53 r (10) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (9) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (10) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax2,d2x1,d2x2]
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
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passF367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have pf72:=prices ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payExtraF72⟩
 norm_num[Line53.total,Line53.offset] at pf72
 have row:=prices ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[b.tn,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.cor,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3; left
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.p17,b.sn,b.hb,b.r0,b.r4,b.r6,fit.high,fit.volume,bound,cap,band.cc,fee,row,h0,h3,h5,h6,h7,pf72]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[b.tn,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3; left
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[b.tn,b.n0,b.n1,b.p14,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,fit.high,mn,bound,cap,band.cc,sig,fee,row,h0,h3,h6,h7,pf72]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

set_option linter.all false

section UnitPriceJoin60
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
theorem spend60 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (boost0:0≤boost) (boostT:boost≤50*dt)
 (pr:Strong53 x z db (2*dt+du) back dt boost):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (passF367 gate fit65 mv.base53 bound ri le band fee prices band.cap)
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (passP367 gate fit65 mv.base53 bound ri le band fee prices band.cap)
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,gg,w,wB⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (priceEarly65 gate fit65 mv bound early)
 ·cases m with
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeG32y60 gate fit65 low crs3 mv bound ri le ((gg rfl).2))
   ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeG64y60 gate fit65 low crs3 mv bound ri le ((gg rfl).2))
   ·exact activeG128y60 fit65 low crs3 mv bound ri le boost0 boostT ((gg rfl).2)
   apply Price72.boost72 boost0; exact activeG256y60 hp lev fit65 low crs3 mv bound ri le ((gg rfl).2)
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeF32y60 gate fit65 low crs3 mv bound ri le w)
   ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeF64y60 gate fit65 low crs3 mv bound ri le w)
   exact activeF128y60 hp lev gate.short63 gate fit65 low crs3 mv bound ri le boost0 (wB (by decide))
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeP32y60 gate fit65 low crs3 mv bound ri le w)
   apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeP64y60 hp lev gate fit65 low crs3 mv bound ri le w)
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeA32y60 gate fit65 low crs3 mv bound ri le w)
   apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeA64y60 hp lev gate fit65 low crs3 mv bound ri le w)
  | even => exact (ne rfl).elim
 have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
 rcases split with rfl|hp
 ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeE32y60 gate fit65 low crs3 mv bound ri le w)
 apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeE64y60 hp lev gate fit65 low crs3 mv bound ri le w)
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitPriceJoin60

section UnitFourthCollision48
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}
namespace Layer47
variable {T:Type*} [DecidableEq T] (tag:K→ T) (U:Finset K)
open B6407Prefix.Sphere47
theorem peel48 (m k:ℕ) (lo:2≤ m) (hi:m< k):
  U.card≤(keep tag U k).card+(m-1)*(hits tag U 1).card+(k-m)*(hits tag U m).card:=by
 rw[←sizes tag U,(keep_spec tag U k).2.2]
 simp only[hits,Finset.card_filter,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
 exact Finset.sum_le_sum (fun a _=>by split_ifs<;>simp only[mul_zero,mul_one]<;>omega)
theorem charge54 (n:ℕ) (hn:35≤n)
  (width:∀j:T,2≤(group tag U j).card→(group tag U j).card≤n):
  U.card≤2*(hits tag U 1).card+5*(hits tag U 3).card+28*(hits tag U 8).card+
   (n-35)*(hits tag U 36).card:=by
 rw[←sizes tag U]
 simp only[hits,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun a _=>?_
 have :=width a
 split_ifs<;>simp only[mul_zero,mul_one]<;>omega
end Layer47
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47
open Layer47
section
def LayerPrice48:Prop:=
 ∀{D:KerD45Data},ChartNative47 D→(∀i,D.k i≤3)→Route47 D →
  ∀(U:Finset K) (P:K→ K[X]),Set.InjOn P U→(∀y∈U,(P y).natDegree≤1048575) →
  (∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0) →
  ∀(l:ℕ) (C:Finset I),(∀i∈C,D.k i=0)→
   (∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+1921)) →
   (∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1)) →
   C.card≤D.n0→∀B:ℕ,UnitCoupon72 l C.card B→U.card≤B
theorem collision_layer48 (price:LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (ch:Chosen u g B) (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card)
  (gap63:∀y∈U,B6401FactorBound.G_val g.WF g.k (Az y)<79501)
  (td:v.t.natDegree=0) (cap:v.V.natDegree≤1048575+(p.r u.z).natDegree)
  (m:ℕ) (lo:2≤m) (B₀:ℕ) (pay:∀l:ℕ,m*l≤(u.drop50 g).card→UnitCoupon72 l (u.drop50 g).card B₀):
  (hits u.tag47 U m).card≤B₀:=by
 obtain ⟨W,sub,inj,eq,pick⟩:=Layer47.select u.tag47 U m (fun y=>(u.bad47 x y).card)
 rw[←eq]
 by_cases ne:W.Nonempty
 case neg=> simp[Finset.not_nonempty_iff_eq_empty.mp ne]
 obtain ⟨a,ma,mx⟩:=Finset.exists_max_image W (fun y=>(u.bad47 x y).card) ne
 have sv:W⊆u.V:=fun y hy=>(all y (sub hy)).mem
 have ha:=sv ma
 have hm:=(u.good a ha).mem
 let d:=(x.d a hm).D
 have base (y:K) (hy:y∈W): ∃A:K[X],u.shift47 a y=u.denom y*A:=by
  have low:1<(group u.tag47 U (u.tag47 y)).card:=lo.trans (pick y hy).1
  obtain ⟨b,hb,nb⟩:=Finset.exists_mem_ne low y
  obtain ⟨mb,eb⟩:=Finset.mem_filter.mp hb
  exact u.shift_exists47 hq (sv hy) (all b mb).mem eb.symm nb.symm a
 choose! Q move using base
 have eqQ:=u.shift_injective47 a ha Q (fun y hy=>sv hy) inj move
 have deg: ∀y∈W,(Q y).natDegree≤1048575:=fun y h=>u.shift_degree47 ha (sv h) cap (move y h)
 have graph: ∀y∈W,d.f0.eval (Q y)=d.f1.eval (Q y)*(Q y).derivative∧d.f1.eval (Q y)≠0:=
  fun y h=>u.shift_graph47 x ha (sv h) (move y h)
 let loss:=(u.bad47 x a).card
 have fits:∀y∈W,1477140≤((fitsProjective47 d (Q y) 1 1)\u.drop50 g).card+loss:=by
  intro y hy
  refine le_trans ?_ ((u.shifted_fits47 x ha (sv hy) (all y (sub hy)).sn td (move y hy)).trans
   (Nat.add_le_add_left (mx y hy) _))
  decide
 obtain ⟨cm,smC,c0⟩:=u.bad_mass47 x hq ch all sz td ha m (pick a ma).1 (pick a ma).2
 have sig63:∀y∈W,FullSignal67 d (fitsProjective47 d (Q y) 1 1):=by
  intro y hy
  let dy:=x.d y (u.good y (sv hy)).mem
  refine gapSignal63 d (Az y) _ ?_ ?_ ?_
  ·rw[←dy.fitSet];exact dy.D.hAz_card
  ·rw[(x.d a hm).weight,(x.d a hm).orders];exact gap63 y (sub hy)
  intro i hi hn
  have away:u.deviation47 g i=0:=by
   by_contra h
   exact hn (c0 i (by simp[drop50,h]))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,?_⟩
  rw[eval_one,mul_one,(x.d a hm).received]
  apply mul_left_cancel₀ (u.denom_eval47 td (all y (sub hy)).sn i)
  have eq:=u.deviation_formula47 g a y i
  dsimp only at eq
  rw[away,mul_zero] at eq
  rw[←eval_mul,←move y hy,shift47,eval_add,eval_mul,u.msg_receiver47 x (sv hy) i hi]
  exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 exact price (x.chart a hm) (x.kcap a hm) (x.route a hm) W Q eqQ deg graph loss (u.drop50 g) c0
  (fun y hy=>by rw[←Nat.add_assoc];exact Nat.add_le_add_right (fits y hy) 1921) sig63 smC B₀ (pay loss cm)
end
section
open B6407HybridP64 (BadOn6407)
theorem positiveBad51 (x:Pin f w g P Az) (hq:q=1∨q=2)
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)) (td:v.t.natDegree=0)
  {a y:K} (ya:y≠a) (hy:u.Admit B g y) (ha:u.Admit B g a)
  (e:u.tag47 y=u.tag47 a):0<(u.bad47 x y).card:=by
 by_contra nh
 have no:=Finset.card_eq_zero.mp (le_antisymm (le_of_not_gt nh) (Nat.zero_le _))
 have ny:=hy.good.mem
 have na:=ha.good.mem
 have dy:(w.P y).natDegree≤wY:=by rw[x.msg y ny];exact (x.d y ny).D.hPdeg
 have da:(w.P a).natDegree≤wY:=by rw[x.msg a na];exact (x.d a na).D.hPdeg
 have non:=power_ne47 hq ya
 let r:=y^q+a^q
 let p₁:=C r⁻¹*(w.P y+w.P a)
 let p₀:=w.P y-C (y^q)*p₁
 have pd:p₁.natDegree≤wY:=by
  unfold p₁
  exact (natDegree_C_mul_le _ _).trans (natDegree_add_le _ _ |>.trans (max_le dy da))
 apply bad y ny
 refine ⟨p₀,p₁,natDegree_sub_le _ _ |>.trans (max_le dy ((natDegree_C_mul_le _ _).trans pd)),pd,?_⟩
 intro i hi
 have z:u.deviation47 g i=0:=by
  by_contra ng
  have h:i∈u.bad47 x y:=Finset.mem_filter.mpr ⟨hi,ng⟩
  rw[no] at h
  exact Finset.notMem_empty _ h
 have fy:=u.msg_receiver47 x hy.mem i hi
 have fa:(w.P a).eval (BinaryIRSProfile.domain i)=u₀ i+a^q*u₁ i:=by
  apply mul_right_cancel₀ (u.denom_eval47 td hy.sn i)
  have h:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) (u.collision_det47 hy.mem ha.mem e)
  simp only[det47,eval_add,eval_zero,eval_mul,fy] at h
  have d:=u.deviation_formula47 g y a i
  dsimp only at d
  rw[z,mul_zero] at d
  linear_combination h-d
 have ev:p₁.eval (BinaryIRSProfile.domain i)=u₁ i:=by
  rw[show p₁=C r⁻¹*(w.P y+w.P a) from rfl,eval_mul,eval_C,eval_add,fy,fa,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←add_mul]
  exact inv_mul_cancel_left₀ non _
 exact ⟨by rw[show p₀=w.P y-C (y^q)*p₁ from rfl,eval_sub,eval_mul,eval_C,fy,ev,add_sub_cancel_right],ev⟩
theorem widthBad51 (x:Pin f w g P Az) (hq:q=1∨q=2)
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)) (ch:Chosen u g B)
  (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card) (td:v.t.natDegree=0)
  (j:RatK) (hit:2≤(group u.tag47 U j).card) :
  (group u.tag47 U j).card≤(u.drop50 g).card:=by
 obtain ⟨y,hy,minimal⟩:=Finset.exists_min_image (group u.tag47 U j)
  (fun y=>(u.bad47 x y).card) (Finset.card_pos.mp (by omega))
 obtain ⟨a,ha,neq⟩:=Finset.exists_mem_ne (show 1<(group u.tag47 U j).card from hit) y
 obtain ⟨my,ey⟩:=Finset.mem_filter.mp hy
 obtain ⟨ma,ea⟩:=Finset.mem_filter.mp ha
 have pos:=u.positiveBad51 x hq bad td neq.symm (all _ my) (all _ ma) (ey.trans ea.symm)
 have cost:=u.bad_mass47 x hq ch all sz td (a:=y) (y:=y) (all _ my).mem
  (group u.tag47 U j).card (by rw[ey]) (by rw[ey];exact minimal)
 exact (Nat.le_mul_of_pos_right _ pos).trans cost.1
theorem pool60 (x:Pin f w g P Az) (hq:q=1∨q=2)
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)) (ch:Chosen u g B)
  (all:∀y∈U,u.Admit B g y) {N:ℕ} (pool:(U.image u.tag47).card≤N):
  U.card≤N*92094+5:=by
 by_cases sz:6≤U.card
 case neg=>omega
 have bound (j:RatK) (_:j∈U.image u.tag47):
    (U.filter fun y=>u.tag47 y=j).card≤92094:=by
  change (group u.tag47 U j).card≤92094
  by_cases hit:2≤(group u.tag47 U j).card
  case neg=>omega
  obtain ⟨y,hy,mn⟩:=Finset.exists_min_image (group u.tag47 U j)
    (fun y=>(u.bad47 x y).card) (Finset.card_pos.mp (by omega))
  obtain ⟨a,ha,ne⟩:=Finset.exists_mem_ne hit y
  obtain ⟨my,ey⟩:=Finset.mem_filter.mp hy
  obtain ⟨ma,ea⟩:=Finset.mem_filter.mp ha
  have td:=(u.collision_cap47 hq (all _ ma).mem (all _ my).mem (ea.trans ey.symm) ne).1
  have hv:=(all _ my).mem
  have mass:=u.bad_mass47 x hq ch all sz td (a:=y) (y:=y) hv 2
    (by rw[ey];exact hit) (by rw[ey];exact mn)
  have low:=(x.area y (u.good y hv).mem).low
  exact (u.widthBad51 x hq bad ch all sz td j hit).trans (mass.2.1.trans (by omega))
 have c:=Finset.sum_le_sum bound
 rw[←Finset.card_eq_sum_card_fiberwise (s:=U) (t:=U.image u.tag47) (f:=u.tag47)
    (fun {_} h=>Finset.mem_image_of_mem _ h),Finset.sum_const,smul_eq_mul] at c
 exact c.trans ((Nat.mul_le_mul_right 92094 pool).trans (Nat.le_add_right _ _))
end
end Equiv
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}
open B6407Prefix.Sphere47
private theorem counts54 (N:ℕ→ℕ) (c size:ℕ) (small:c≤850)
  (first:N 1≤187200000000000000)
  (cover:∀n:ℕ,35≤n→c≤n→size≤2*N 1+5*N 3+28*N 8+(n-35)*N 36)
  (bill:∀m:ℕ,2≤m→∀z:ℕ,(∀l:ℕ,m*l≤c→UnitCoupon72 l c z)→N m≤z):
  size≤1330000000000000000:=by
 by_cases c0:c≤118
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy0x3 (by omega) c0 h)
  have p8:=bill 8 (by decide) 8000000000000000 (fun l h=>unitBuy0x8 (by omega) c0 h)
  have p36:=bill 36 (by decide) 8000000000000000 (fun l h=>unitBuy0x36 (by omega) c0 h)
  have z:=cover 118 (by decide) c0
  clear * - z first p3 p8 p36;omega
 by_cases c1:c≤177
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy119x3 (by omega) c1 h)
  have p8:=bill 8 (by decide) 6300000000000000 (fun l h=>unitBuy119x8 (by omega) c1 h)
  have p36:=bill 36 (by decide) 5064000000000000 (fun l h=>unitBuy119x36 (by omega) c1 h)
  have z:=cover 177 (by decide) c1
  clear * - z first p3 p8 p36;omega
 by_cases c2:c≤221
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy178x3 (by omega) c2 h)
  have p8:=bill 8 (by decide) 5250000000000000 (fun l h=>unitBuy178x8 (by omega) c2 h)
  have p36:=bill 36 (by decide) 4020000000000000 (fun l h=>unitBuy178x36 (by omega) c2 h)
  have z:=cover 221 (by decide) c2
  clear * - z first p3 p8 p36;omega
 by_cases c3:c≤235
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy222x3 (by omega) c3 h)
  have p8:=bill 8 (by decide) 5250000000000000 (fun l h=>unitBuy222x8 (by omega) c3 h)
  have p36:=bill 36 (by decide) 3743000000000000 (fun l h=>unitBuy222x36 (by omega) c3 h)
  have z:=cover 235 (by decide) c3
  clear * - z first p3 p8 p36;omega
 by_cases c4:c≤271
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy236x3 (by omega) c4 h)
  have p8:=bill 8 (by decide) 4421000000000000 (fun l h=>unitBuy236x8 (by omega) c4 h)
  have p36:=bill 36 (by decide) 3269000000000000 (fun l h=>unitBuy236x36 (by omega) c4 h)
  have z:=cover 271 (by decide) c4
  clear * - z first p3 p8 p36;omega
 by_cases c5:c≤303
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy272x3 (by omega) c5 h)
  have p8:=bill 8 (by decide) 4400000000000000 (fun l h=>unitBuy272x8 (by omega) c5 h)
  have p36:=bill 36 (by decide) 2875000000000000 (fun l h=>unitBuy272x36 (by omega) c5 h)
  have z:=cover 303 (by decide) c5
  clear * - z first p3 p8 p36;omega
 by_cases c6:c≤329
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy304x3 (by omega) c6 h)
  have p8:=bill 8 (by decide) 4400000000000000 (fun l h=>unitBuy304x8 (by omega) c6 h)
  have p36:=bill 36 (by decide) 2627000000000000 (fun l h=>unitBuy304x36 (by omega) c6 h)
  have z:=cover 329 (by decide) c6
  clear * - z first p3 p8 p36;omega
 by_cases c7:c≤374
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy330x3 (by omega) c7 h)
  have p8:=bill 8 (by decide) 3586000000000000 (fun l h=>unitBuy330x8 (by omega) c7 h)
  have p36:=bill 36 (by decide) 2341000000000000 (fun l h=>unitBuy330x36 (by omega) c7 h)
  have z:=cover 374 (by decide) c7
  clear * - z first p3 p8 p36;omega
 by_cases c8:c≤443
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy375x3 (by omega) c8 h)
  have p8:=bill 8 (by decide) 3400000000000000 (fun l h=>unitBuy375x8 (by omega) c8 h)
  have p36:=bill 36 (by decide) 1957000000000000 (fun l h=>unitBuy375x36 (by omega) c8 h)
  have z:=cover 443 (by decide) c8
  clear * - z first p3 p8 p36;omega
 by_cases c9:c≤475
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy444x3 (by omega) c9 h)
  have p8:=bill 8 (by decide) 3400000000000000 (fun l h=>unitBuy444x8 (by omega) c9 h)
  have p36:=bill 36 (by decide) 1819000000000000 (fun l h=>unitBuy444x36 (by omega) c9 h)
  have z:=cover 475 (by decide) c9
  clear * - z first p3 p8 p36;omega
 by_cases c10:c≤690
 ·have p3:=bill 3 (by decide) 12394000000000000 (fun l h=>unitBuy476x3 (by omega) c10 h)
  have p8:=bill 8 (by decide) 2561000000000000 (fun l h=>unitBuy476x8 (by omega) c10 h)
  have p36:=bill 36 (by decide) 1254000000000000 (fun l h=>unitBuy476x36 (by omega) c10 h)
  have z:=cover 690 (by decide) c10
  clear * - z first p3 p8 p36;omega
 by_cases c11:c≤850
 ·have p3:=bill 3 (by decide) 14004000000000000 (fun l h=>unitBuy691x3 (by omega) c11 h)
  have p8:=bill 8 (by decide) 2400000000000000 (fun l h=>unitBuy691x8 (by omega) c11 h)
  have p36:=bill 36 (by decide) 900000000000000 (fun l h=>unitBuy691x36 (by omega) c11 h)
  have z:=cover 850 (by decide) c11
  clear * - z first p3 p8 p36;omega
 omega
theorem collisionAffine48 (price:Equiv.LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (u:v.Equiv w) (ch:Chosen u g B) (U:Finset K) (all:∀y∈U,u.Admit B g y)
  (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
  (gap63:∀y∈U,B6401FactorBound.G_val g.WF g.k (Az y)<79501)
  (first:∀W⊆U,Set.InjOn u.tag47 W→W.card≤187200000000000000):
  ∃D⊆U,U.card≤D.card+1330000000000000000∧(D.image u.tag47).card≤90000010000:=by
 by_cases coll:Set.InjOn u.tag47 U
 ·have s:=first U (Finset.Subset.refl U) coll
  exact ⟨∅,Finset.empty_subset _,by simp;omega,by simp⟩
 by_cases sz:6≤ U.card
 case neg=>
  exact ⟨U,Finset.Subset.refl U,by omega,Finset.card_image_le.trans (by omega)⟩
 have pair:∃y∈U,∃a∈U,u.tag47 y=u.tag47 a∧y≠a:=by
  by_contra! h
  exact coll (fun y hy a ha e=>h y hy a ha e)
 obtain ⟨y,hy,a,ha,e,ne⟩:=pair
 obtain ⟨td,cap⟩:=u.collision_cap47 hq (all y hy).mem (all a ha).mem e ne
 let tag:=u.tag47
 let C:=(u.drop50 g).card
 have bill:=u.collision_layer48 price x hq ch all sz gap63 td cap
 obtain ⟨R,sr,ir,cr,_⟩:=Layer47.select tag U 1 (fun _=>0)
 have ss:(Layer47.hits tag U 1).card≤187200000000000000:=by rw[←cr];exact first R sr ir
 by_cases small:C≤850
 ·have widths (n:ℕ) (hn:35≤n) (cn:C≤n) :=
   Layer47.charge54 tag U n hn (fun j h=>(u.widthBad51 x hq bad ch all sz td j h).trans cn)
  have paid:=counts54 (fun m=>(Layer47.hits tag U m).card) C U.card small ss widths bill
  exact ⟨∅,Finset.empty_subset _,by simpa using paid,by simp⟩
 -- Above 850 the seven-fold layer can use the last small-case ticket.
 have p7:(Layer47.hits tag U 7).card≤3000000000000000:=
  bill 7 (by decide) _ (fun l h=>unitBuy851x7 (show 851≤C by omega) h)
 have p36:(Layer47.hits tag U 36).card≤90000010000:=
  bill 36 (by decide) _ (fun l h=>unitBuy851x36 (show 851≤C by omega) h)
 obtain ⟨sub,im,_⟩:=Layer47.keep_spec tag U 36
 have cnt:=Layer47.peel48 tag U 7 36 (by decide) (by decide)
 refine ⟨_,sub,?_,(Finset.card_le_card im).trans p36⟩
 clear * - p7 ss cnt
 omega
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFourthCollision48
