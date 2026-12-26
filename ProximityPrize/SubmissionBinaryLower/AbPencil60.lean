import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.StableF6463
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.PointF6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.FreshA6464
import ProximityPrize.SubmissionBinaryLower.LocalA64At64x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_3_01
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.AbRank60

set_option Elab.async false
section Batch68H16PassF367
set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
 have row:=prices ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.cor,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,b.bn,b.dn,b.un,b.r0,b.r3,b.r6,gate.short41b,mn,fit.range,fit.volume,h0,h4,h7,fee,row,band.cc,band.xx,cap]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,b.bn,b.dn,b.un,b.r0,b.r4,b.r6,gate.short41b,mn,fit.range,fit.volume,h0,h4,h7,fee,row,band.cc,band.xx,cap]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68H16PassF367

section Batch68PriceProofF6463
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin100:=prices ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF64x68p25939a5650⟩
  have coin203:=prices ⟨18381468,17570575,-16502633,4020825,9615110,8266737,-1348072,0,3097355,50,248080,3233328,-6843250,0,420281,0,172072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF64_1_63⟩
  have coin285:=prices ⟨380730093,109819379,-415363107,91827719,115854784,-147998317,-38161470,0,34896208,0,0,5000002400,-78643705,320,5118518,0,1947018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x0x60⟩
  have coin333:=prices ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_2_63⟩
  norm_num[Line53.total,Line53.offset] at coin100 coin203 coin285 coin333
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p1:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1


  have new1:=prices ⟨18381468,17570575,-16502633,4020825,9615110,8266737,-1348072,0,3097355,50,248080,3233328,-6843250,0,420281,0,172072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF64_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1


  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mn,band.cap,band.cc,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,new1,fee,layer]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,band.xx,fit65.variation,gate.short41b,fee,layer,coin333]
    ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,band.cc,band.xx,fee,layer,p1,coin203,coin100]
   ·rw[max_eq_right cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,new1,fee,cut,layer]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,band.xx,fit65.variation,gate.short41b,fee,mn,layer,coin333]
    ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,band.xx,fee,mn,cut,layer,p1,coin203,coin100]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,mn,band.cap,band.cc,p1,new1,jn,ln,gn,gm,failure,fee,layer]
    ·left;linarith only[b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,band.cap,band.cc,band.xx,gate.short41b,fee,jo,lm,gn,failure,layer,coin333,coin285]
    ·have aff68_0:=prices ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF64x68p25939a5650⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     right;left;linarith only[b.n1,b.n3,b.p9,b.p14,b.p15,b.p17,b.tn,b.sn,b.ha,b.hb,b.hm,band.cc,band.xx,gate.short41b,u0,fee,jn,lm,gn,gm,failure,layer,coin333,aff68_0]
   ·rw[max_eq_right cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,u0,ri,mn,band.cap,band.cc,p1,new1,jn,ln,gn,gm,failure,fee,layer]
    ·left;linarith only[b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,band.cap,band.cc,band.xx,gate.short41b,fee,mn,jo,lm,gn,failure,layer,coin333,coin285]
    ·have aff68_0:=prices ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF64x68p25939a5650⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     right;left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.sn,b.ht,b.ha,b.r4,band.cc,band.xx,gate.cross15,u0,fee,mn,jn,lm,gn,gm,failure,cut,layer,coin333,aff68_0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,p1,new1,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,p1,new1,jn,ln,lm,gn,failure,fee,cut]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofF6463

section Batch68PriceProofA6463
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin141:=prices ⟨18568269,17508275,-16443695,5063789,8523645,-7329507,0,0,5088514,3612093,247198,3526531,-8030294,2462300,406732,82571,410380⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_2_64 (by omega)⟩
  have coin233:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 (by omega)⟩
  have coin235:=prices ⟨1684235600,1925738800,-1808694200,559830500,934628800,-805080000,0,0,558256100,0,27939306,182850500,-878285317,270492500,44542068,10535200,44568096⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y61 (by omega)⟩
  norm_num[Line53.total,Line53.offset] at coin141 coin233 coin235
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1684235600,1925738800,-1808694200,559830500,934628800,-805080000,0,0,558256100,0,27939306,182850500,-878285317,270492500,44542068,10535200,44568096⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y61 hp⟩
  norm_num[Line53.total,Line53.offset] at p3


  have fresh0:=prices ⟨150000450,148511328,-149999900,68406235,56042090,-124447726,-20755365,1500000,13373600,50,652645,3549490,-49375322,14958004,3488550,5381365,1285139⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_0_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh0
  have fresh1:=prices ⟨18533909,17519734,-16454536,5119912,8476445,-13595756,0,0,5459152,9861370,247361,3472599,-8027680,2623074,359132,11189,437176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  have fresh2:=prices ⟨18568269,17508275,-16443695,5063789,8523645,-7329507,0,0,5088514,3612093,247198,3526531,-8030294,2462300,406732,82571,410380⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_2_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh2
  constructor
  ·linarith only[b.n0,b.n1,b.p8,b.p10,b.p15,b.p16,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,fit65.high,fit65.variation,pp,mn,band.cc,p1,fee]
  ·linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,fit65.volume,pp,mn,band.cc,p1,fee]
  ·intro db0 dt0 du0 ix0
   by_cases heq:P=64
   ·rcases band.layer64 heq with mid|mid|mid
    ·linarith only[b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,fit65.low,band.mn,fee,pp,p2,p3,fresh2,mid]
    ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,fit65.variation,band.mn,fee,pp,fresh0,mid]
    ·linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,fee,pp,p2,p3,fresh1,fresh2,mid]
   have high:128≤P:=by unfold Levels53 at lev;omega
   have fine:=band.fine high
   linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,fit65.low,fit65.range,band.mn,fee,pp,p2,p3,fresh2,fine]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have coin8:=prices ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At64x65_1⟩
    have coin89:=prices ⟨1314582838,795421664,-1286980293,380685263,673396329,-1054065592,2832986,0,335320407,768694958,22096229,63208986,-627548314,165340445,39842895,18277291,27556724⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA64x68pc3cb81c612⟩
    norm_num[Line53.total,Line53.offset] at coin8 coin89


    have locpi1:=prices ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At64x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1


    rcases band.layer64 heq with layer|layer|layer
    ·left;linarith only[b.n0,b.p8,b.p10,b.p15,b.p17,b.sn,b.ht,b.ha,b.ixn,b.r0,band.cap,band.cc,band.xx,gate.cross15,band.mn,u0,fee,pp,jn,lm,gn,gm,failure,layer,coin89,p2,coin8,hpp]
    ·left;linarith only[b.n0,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,fit65.variation,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,jt,jo,lm,gn,failure,fee,layer]
    ·rcases band.sharp64 heq with big|big|big
     ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,pp,mn,band.cc,p2,jn,lm,gn,gm,failure,fee,locpi1,layer,big]
     ·left;linarith only[b.n0,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,fit65.variation,mn,band.cc,band.xx,p1,fresh0,jt,jo,lm,gn,failure,fee,hpp,layer,big]
     ·have aff68_0:=prices ⟨1314582838,795421664,-1286980293,380685263,673396329,-1054065592,2832986,0,335320407,768694958,22096229,63208986,-627548314,165340445,39842895,18277291,27556724⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA64x68pc3cb81c612⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r4,b.r6,band.cc,band.xx,band.mn,u0,fee,pp,p2,jn,lm,gn,failure,locpi1,big,gate.cross15,aff68_0]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)


    have locpi1:=prices ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At128x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1
    rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·left;linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i0,i1,i3,i4]
    ·left;linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.xx,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i0,i1,i3]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i0,i1]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i1,i2]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.r6,u0,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i1,i2]
    ·have aff68_0:=prices ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA128x68p7fe7469eb5⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     right;left;linarith only[b.n0,b.n1,b.p8,b.p15,b.p17,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,band.mn,u0,fee,p2,jn,lm,gn,gm,failure,hpp,fine,i0,gate.cross15,aff68_0]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have coin87:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68p95f3ae9b55⟩
    norm_num[Line53.total,Line53.offset] at coin87
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At256x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0


    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.ixn,b.r0,b.r6,u0,fee,jn,lm,gn,gm,failure,i0,i1,i3,i4,coin87,coin233,hpp]
    ·left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.ixn,b.r0,b.r6,band.xx,u0,fee,jn,lm,gn,gm,failure,i0,i1,i3,coin87,p1,hpp]
    ·have aff68_0:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     left;linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,b.p16,b.sn,b.ha,b.ixn,b.r0,b.r4,band.cc,band.xx,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,mv.core.plain53.r0,aff68_0]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i2]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i2]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i2]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,fine256,locpi0,i0]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)


    have aff68_0:=prices ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA512x68p9fc0872810⟩
    norm_num[Line53.total,Line53.offset] at aff68_0
    right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.p17,b.sn,b.ht,b.ha,b.hb,band.cap,band.cc,band.xx,band.mn,u0,fee,p2,jn,lm,gn,gm,failure,hpp,gate.cross15,aff68_0]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨18639843,17484404,-16421113,4946886,8621966,-13568252,0,0,4505203,50,246860,3638874,-8037976,2213976,464825,214595,368996⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At1024x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cap,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)


    left;linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,band.cc,band.xx,gate.cross15,band.mn,u0,fee,jn,ln,gn,gm,failure,hpp,fine2048,p2,fresh1]
  ·linarith only[b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,band.cap,band.cc,band.xx,fit65.low,fit65.range,gate.crossFour68,band.mn,fee,pp,jt,ln,lm,gn,failure,coin235,p2,coin141]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofA6463

section Batch68PriceEarly65
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 6400
/-- Pay the moving cut directly from the height-sixteen rows, using
    the range and variation bounds for the last two obligations. -/
theorem priceEarly65 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (a:Early53 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) ∧
  MixWitness62 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 :Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.base53
 have b:=mv.core.plain53
 have dn:=mv.dn
 have tn:=mv.tn
 have un:2*dt≤2*dt+du:=by linarith only[mv.un]
 obtain ⟨⟨mn,split⟩,sel,joint,cr,xr,sr,w2,band,fee,_,mfee,duo⟩:=a
 simp only[Fee53] at fee
 cases sel with
 | psi =>
  have s4_3_01:=duo ⟨100004,100004,-93671,27958,49621,-22425,-23227,0,6157,4,1811,20493,-23379,4,2563,0,442⟩ 1525 ⟨by decide,by decide,by decide,charge65_s4_3_01⟩
  norm_num[Line53.total,Line53.offset] at s4_3_01
  have s4_big_01:=duo ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ 259 ⟨by decide,by decide,by decide,charge65_s4_big_01⟩
  norm_num[Line53.total,Line53.offset] at s4_big_01
  have s4_high_01:=duo ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ 2694 ⟨by decide,by decide,by decide,charge65_s4_high_01⟩
  norm_num[Line53.total,Line53.offset] at s4_high_01
  have s4_joint_01:=duo ⟨100004,112854,-105947,36667,50895,-87551,-26021,0,5902,75113,0,99984,-26088,4,3129,0,1507⟩ 2 ⟨by decide,by decide,by decide,charge65_s4_joint_01⟩
  norm_num[Line53.total,Line53.offset] at s4_joint_01
  have s4_range_01:=duo ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ 2999 ⟨by decide,by decide,by decide,charge65_s4_range_01⟩
  norm_num[Line53.total,Line53.offset] at s4_range_01
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee mfee
   constructor
   ·linarith only[dn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,h,base.n3,base.p9,base.p10,base.p15,base.p16,base.p17,base.ht,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,base.n3,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0
    linarith only[dn,tn,un,fee,mfee,s4_3_01,s4_big_01,s4_high_01,s4_joint_01,s4_range_01,h,base.p9,base.p10,base.p11,base.p14,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.cross15,band.cap,band.cc,band.xx]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·left;linarith only[un,mn,fee,mfee,s4_3_01,s4_big_01,s4_joint_01,s4_range_01,h,jn,gn,gd,failure,base.n3,base.p8,base.p9,base.p10,base.p15,base.p16,base.p17,base.ht,base.r0,base.r6,gate.cross15,band.cap,band.cc,band.xx]
    ·linarith only[dn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_range_01,h,jt,ln,gn,failure,base.n3,base.p10,base.p15,base.p16,base.sn,base.ha,base.ixn,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
  ·rw[max_eq_right cut] at fee mfee
   constructor
   ·linarith only[dn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,cut,h,base.n3,base.p10,base.p15,base.sn,base.ht,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,cut,base.n3,base.p9,base.p10,base.p15,base.sn,base.hm,base.ixn,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0
    linarith only[dn,tn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_high_01,s4_joint_01,s4_range_01,cut,h,base.p9,base.p10,base.p15,base.sn,base.hm,base.ixn,gate.cross15,band.cap,band.cc,band.xx]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·left;linarith only[un,mn,fee,mfee,s4_3_01,s4_big_01,s4_joint_01,s4_range_01,cut,h,jn,gn,gd,failure,base.n3,base.p10,base.p15,base.sn,base.ht,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
    ·linarith only[dn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_range_01,cut,h,jt,ln,gn,failure,base.n3,base.p10,base.p15,base.sn,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
 | aux =>
  have row:=duo ⟨25004,25004,-23544,10341,9099,-5566,-3222,0,2978,0,0,22378,-8385,1582,781,247,64⟩ 263 ⟨by decide,by decide,by decide,earlyaux64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  exfalso
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
  ·rw[max_eq_right cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
 | skip =>
  have s6_3_01:=duo ⟨100004,100004,-93671,25299,52280,-77568,-25783,0,8360,55147,1811,20544,-21221,4,1532,3,1676⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_3_01⟩
  norm_num[Line53.total,Line53.offset] at s6_3_01
  have s6_5_01:=duo ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_5_01⟩
  norm_num[Line53.total,Line53.offset] at s6_5_01
  have s6_big_01:=duo ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_big_01⟩
  norm_num[Line53.total,Line53.offset] at s6_big_01
  have s6_high_01:=duo ⟨100004,154080,-241506,52362,68400,20758,-47638,4,15805,4,0,131129,-24761,4,4,3128,1707⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_high_01⟩
  norm_num[Line53.total,Line53.offset] at s6_high_01
  have s6_joint_01:=duo ⟨100004,115766,-108671,38015,51805,-89810,-33952,0,10087,79630,0,98733,-19538,4,880,2250,1030⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_joint_01⟩
  norm_num[Line53.total,Line53.offset] at s6_joint_01
  have s6_range_01:=duo ⟨100004,100004,-194473,54170,70837,25004,-45830,4,14587,4,0,137496,-29163,3,1045,2085,2081⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_range_01⟩
  norm_num[Line53.total,Line53.offset] at s6_range_01
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   constructor
   ·linarith only[dn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,h,base.n3,base.p8,base.p9,base.p10,base.p15,base.p16,base.sn,base.ht,base.ha,base.r0,b.r0,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.p16,base.ixn,base.r6,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0
    linarith only[dn,tn,un,mn,fee,s6_3_01,s6_5_01,s6_big_01,h,base.n0,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·left;linarith only[un,mn,fee,s6_3_01,s6_5_01,s6_big_01,h,jn,ln0,gn,gd,failure,base.n3,base.p15,base.p16,base.p17,base.sn,base.ht,base.ha,base.hb,base.ixn,base.r0,base.r6,gate.cross15,band.cap,band.cc,band.xx]
    ·linarith only[dn,un,mn,fee,s6_3_01,s6_big_01,s6_range_01,h,jt,ln,gn,failure,base.n3,base.p15,base.p16,base.p17,base.sn,base.ha,base.hb,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
  ·rw[max_eq_right cut] at fee
   constructor
   ·linarith only[dn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,cut,h,base.n3,base.p9,base.p10,base.p15,base.ht,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,cut,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0
    linarith only[dn,tn,un,mn,fee,s6_3_01,s6_5_01,s6_big_01,cut,h,base.n0,base.p8,base.p9,base.p10,base.p11,base.p15,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·left;linarith only[un,mn,fee,s6_3_01,s6_5_01,s6_big_01,cut,h,jn,ln0,gn,gd,failure,base.n3,base.p10,base.p15,base.sn,base.ht,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
    ·linarith only[dn,un,mn,fee,s6_3_01,s6_big_01,s6_range_01,cut,h,jt,ln,gn,failure,base.n3,base.p15,base.sn,base.ha,base.hb,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceEarly65

section Batch68AbPencil60
set_option linter.all false

section UnitAbRel60
section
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
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Measure
variable {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
 (hc:c+z≤k-l) (hn:0≤c)
 (unpaid:1000000*(k-l)+1189100*l-1098466*v-78933*z<288003000000)
include h hc hn unpaid
theorem six60 (mu:1000000*(k-l)+1175133*l-1103560*v-85519*z<285700000000)
 (bd:4*β+l≤k+m)
 (U:ℤ) (bu:4*U+l≤k+m+3) (price:4*U+2097163+8*v≤8*k) :
  24*U+24*β+12*B+14*l+24*w+7*m+3*c<8*j+12*d+76*v:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
theorem five60 (tt:t≤702994) {W:ℤ} (wu:4*W+2097156+B≤2*t+4*k) :
  4*(3*113411+2*β+2*W)+5*B+4*l+8*w+3*m+2*c<2*j+4*d+33*v+2097152:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
theorem four60 (mu:1000000*(k-l)+1175133*l-1103560*v-85519*z<285700000000) (bd:4*β+l≤k+m) :
  16*k+8*β+2*B+3*l+4*w+3*m+2*c<2*j+4*d+35*v+4194326:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace Cut60
structure Info (j d B l e yy:ℤ):Prop where
 nn:0≤d∧0≤B∧0≤l∧0≤yy
 high:3*yy≤e
 bonus:0<yy→yy=1∧4≤B∧(e%2=1→5≤B+l)
 even:j%2=0
 odd:e%2=1→1≤B+l
variable {j d B l e yy D:ℤ} (h:Info j d B l e yy)
include h
-- The selected row is charged in addition to the common column orders.
theorem low68 (small:j≤1+e)
 (n u t:ℤ) (an:yy≤n) (nd:2*d+7*yy≤4*n+B)
 (as0:n≤u) (ae:2*d+4*yy+l+e≤4*u+B)
 (bt:yy≤t) (bt0:e-1≤4*t)
 (bill:3*n+3*yy+min (u-n) (t-yy)≤D):
 8*j+12*d+76*yy≤8*D+12*B+14*l+7*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 ·obtain ⟨_,_,bo⟩:=p hY
  by_cases he:e%2=1
  ·have:=bo he;omega
  omega
 by_cases he:e%2=1
 ·have:=hx1 he;omega
 omega
theorem high68 (big:1+e<j) (zl:0<yy→l=0)
 (w:ℤ) (hw:0≤w) (reserve:2*w+4*yy+(e+2)/4-yy≤D)
 (able:4*d+2*j+(if w=0 then 2 else 3)*yy≤4*w+B+3*l+2*e):
 8*j+12*d+76*yy≤8*D+12*B+14*l+7*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 ·obtain ⟨_,_,bo⟩:=p hY
  have:=zl hY
  by_cases he:e%2=1
  ·have:=bo he;split_ifs at able<;>omega
  by_cases minimal:B=4
  ·by_cases edge:e=4
   ·split_ifs at able<;>omega
   split_ifs at able<;>omega
  split_ifs at able<;>omega
 by_cases he:e%2=1
 ·have:=hx1 he;split_ifs at able<;>omega
 split_ifs at able<;>omega
theorem six (low: j≤1+e → 6*d+27*yy≤4*D+3*B)
 (hi:1+e<j → 4*d+2*j+11*yy≤2*D+B+3*l+2*e) :
  8*j+12*d+76*yy≤8*D+12*B+12*l+8*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j≤1+e
 ·have a:=low hx
  by_cases hY:0<yy
  ·obtain ⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1
   ·have:=bo he;omega
   omega
  by_cases he:e%2=1
  ·have odd:=hx1 he
   by_cases hb:B=1
   ·have : 6*d≤4*D+2:=by omega
    omega
   omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·obtain ⟨_,_,_⟩:=p hY;omega
 omega
theorem four (low:j≤1+e→4*d+18*yy≤4*D+2*B)
 (hi:1+e<j → 4*d+2*j+13*yy≤4*D+B+3*l+2*e):
  2*j+4*d+33*yy≤4*D+5*B+4*l+3*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j≤1+e
 ·have:=low hx
  by_cases hY:0<yy
  ·obtain ⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1
   ·have:=bo he;omega
   omega
  by_cases he:e%2=1
  ·have:=hx1 he;omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·obtain ⟨_,_,bo⟩:=p hY
  by_cases he:e=3
  ·have:=bo (by omega);omega
  omega
 omega
theorem four66 (low:j≤1+e→4*d+18*yy≤4*D+2*B)
 (odd:e%2=1→yy=0→4*d+2≤4*D+2*B)
 (hi:1+e<j→4*d+2*j+12*yy≤4*D+B+3*l+2*e):
  2*j+4*d+19*yy≤4*D+2*B+3*l+3*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,_⟩:=h
 by_cases hx:j≤1+e
 ·have:=low hx
  by_cases hY:0<yy
  ·obtain ⟨_,_,_⟩:=p hY;omega
  by_cases he:e%2=1
  ·have:=odd he (by omega);omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·obtain ⟨_,_,_⟩:=p hY;omega
 omega

end Cut60
namespace Measure
theorem bill60 {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
 (hc:c+z≤k-l) (hn:0≤c)
 (unpaid:1000000*(k-l)+1189100*l-1098466*v-78933*z<288003000000)
 (bd:4*β+l≤k+m) (bound:4*v+2*t+2097156+B≤10*k+4*l):
 8*k+4*β+3*B+5*l+4*m+4*w+4000<2*j+2*d+27*v+2097163:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace AbRow
variable {z:K}
theorem common_order68 (y:AbRow g p z) (i:K→+*F) (x:F):
 let k:=(v4 i x y.E+2)/4
 At4 i x y.A k∧At4 i x y.β k:=by
 intro k
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
 have vb0:=((a40 i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[←bp] at vb0
 have vb:=vb0 (pow_ne_zero _ y.bn)
 rw[vpow i x y.bn] at vb
 have u:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
  rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have va0:At4 i x (y.A^4) (v4 i x y.E-1):=by
  rw[u]
  exact At4.add (((a40 i x (Ndom.derivative*f.a z)).mul (a4 i x y.E)).weaken (by omega))
   (((a40 i x Ndom).mul vb0).weaken (by omega))
 have va:=va0 (pow_ne_zero _ y.an)
 rw[vpow i x y.an] at va
 constructor<;>intro _<;>unfold k<;>omega

/-- In the fourth-power identity, differentiating the product on
the right preserves all but one order of E in the projected row. -/
theorem project68 (y:AbRow g p z) (i:K→+*F) (x:F):
 At4 i x (y.A*p.dd g z+y.β*p.FF z) (v4 i x g.t+(v4 i x y.E+2)/4):=by
 let L:=y.A*p.dd g z+y.β*p.FF z
 let γ:=C y.w.γ
 have ae:γ^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  unfold γ
  rw[←map_pow,y.w.mg,←y.w.md,y.aeq]
 have row:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at row
 obtain ⟨P,ep⟩:=row
 let M:=y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+γ*y.c.n*g.hz z*g.t
 have eq:M^2+Ndom*L^4=g.t^4*(γ^2*y.E*r.l*P):=by
  unfold M L
  rw[dual_factor47,←ae,←p.jet g z,y.mm]
  linear_combination γ^2*y.E*r.l*g.t^2*ep
 have df:=congrArg derivative eq
 rw[derivative_add,derivative_square,zero_add,derivative_mul,derivative_fourth,
  mul_zero,add_zero,derivative_mul (f:=g.t^4),derivative_fourth,zero_mul,zero_add,y.w.md] at df
 have h:=(((((a40 i x (γ^2)).mul (a4 i x y.E)).mul (a40 i x r.l)).mul (a40 i x P))).deriv
 have left:=((a4 i x g.t).pow 4).mul h
 rw[←df] at left
 intro ln
 have n:=left (mul_ne_zero (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln))
 rw[vmul i x (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln),vconst,vpow i x ln] at n
 omega

variable (y:AbRow g p z) (i:K→+*F) (x:F)
theorem high60 (hi:1+v4 i x y.E<v4 i x y.J) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m):
  4*v4 i x y.Δ+2*v4 i x y.J ≤
  4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+3*v4 i x r.l+2*v4 i x y.E:=by
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.hcharge i x (by omega)
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 have u:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=u (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*max 0 (v4 i x g.t-m)
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
    (((a40 i x _).mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn),vmul i x n y.b_ne,vpow i x hn] at b
 unfold L at b
 omega
theorem high64 (hi:1+v4 i x y.E<v4 i x y.J) {M:K[X]} (mn:M≠0)
 (fd:g.t∣M*p.FF z) (dd:g.t∣M*p.dd g z)
 (reserve:v4 i x (loc (Twin.triple49 y.D))≤v4 i x M)
:
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Twin.triple49 y.D))≤
   4*v4 i x M+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 -- Keep one order from a at each triple site. The other summand
 -- has four spare orders there since M vanishes as well.
 let m:=v4 i x g.t-v4 i x M
 have fm:At4 i x (p.FF z) m:=by
  intro n
  have h:=vdvd i x (mul_ne_zero mn n) fd
  rw[vmul i x mn n] at h
  unfold m;omega
 have dm:At4 i x (p.dd g z) m:=by
  intro n
  have h:=vdvd i x (mul_ne_zero mn n) dd
  rw[vmul i x mn n] at h
  unfold m;omega
 let u:=v4 i x (loc (Twin.triple49 y.D))
 have un:0≤u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.v_bound49 i x pos).1
   have e:=(Twin.vtriple49 i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u≤_ at reserve
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.hcharge i x (by omega)
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 have pow64:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=pow64 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*v4 i x M+u
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
    ((aa.mul v).weaken (by unfold L m;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn),vmul i x n y.b_ne,vpow i x hn] at b
 unfold L at b
 unfold u at *
 omega
-- The pivot construction supplies a local order instead of a polynomial.
theorem high67 (hi:1+v4 i x y.E<v4 i x y.J) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m)
 (reserve:v4 i x (loc (Twin.triple49 y.D))≤max 0 (v4 i x g.t-m)):
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Twin.triple49 y.D))≤
   4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let u:=v4 i x (loc (Twin.triple49 y.D))
 have un:0≤u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.v_bound49 i x pos).1
   have e:=(Twin.vtriple49 i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u≤_ at reserve
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.hcharge i x (by omega)
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 have pow64:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=pow64 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*(max 0 (v4 i x g.t-m))+u
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
    ((aa.mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn),vmul i x n y.b_ne,vpow i x hn] at b
 unfold L at b
 unfold u at *
 omega
theorem moving65 (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)≤D):
 12*v4 i x y.Δ+8*v4 i x y.J≤24*v4 i x (p.FF z)+7*v4 i x y.E+8*D+3*v4 i x (Twin.core47 (f.a z)):=by
 have dn:0≤D:=by have:=vnn i x y.A;have:=vnn i x y.β;omega
 have a:=y.va i x
 have mn:=vnn i x y.m
 have vn:=vnn i x (f.a z)
 have ee:=vnn i x y.E
 have m:=y.vmb i x
 have bl:=vnn i x (f.b z)
 have ll:=vnn i x r.l
 have ev:=y.j_even i x
 have an:=f.an z y.hz
 have cr:v4 i x (f.a z)-1≤v4 i x (Twin.core47 (f.a z)):=by
  apply (show At4 i x (Twin.core47 (f.a z)) (v4 i x (f.a z)-1) from ?_) (cgne an)
  obtain ⟨g₁,g₂,h₁⟩:=cgbez53 (f.a z)
  rw[h₁]
  apply At4.add
  ·apply At4.weaken ((a4 i x (f.a z)).mul (a40 i x _))
   omega
  apply At4.weaken ((a4 i x (f.a z)).deriv.mul (a40 i x _))
  omega
 have cn:=vnn i x (Twin.core47 (f.a z))
 have ce:v4 i x (Twin.core47 (f.a z))%2=0:=by
  obtain ⟨H,e⟩:=(derivative_eq_zero_iff_sq _).mp (Twin.core47_flat (f.a z))
  have hn:H≠0:=by intro t;have h:=cgne an;rw[e,t,sq,zero_mul] at h;contradiction
  rw[e,vpow i x hn]
  omega
 -- Both fourth powers contain the entire product a E up to one
 -- derivative. The selected determinant row retains this common order.
 have common:v4 i x (f.a z)+v4 i x y.E-1≤4*D:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[←bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[vpow i x y.bn] at vb
  have u:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:At4 i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact At4.add ((((a40 i x Ndom.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
     (((a40 i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[vpow i x y.an] at va
  omega
 by_cases d:0<v4 i x y.Δ
 case neg=>
  have v:=y.vj i x
  have f0:=vnn i x (p.FF z)
  omega
 have d2:0< v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have bound:v4 i x y.J+v4 i x y.σ.R≤v4 i x y.E:=by
  have h:At4 i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply At4.add
   ·apply At4.weaken ((a4 i x y.σ.R).mul (a40 i x g.t))
    omega
   apply At4.weaken ((a4 i x (delta y.σ)).mul (a40 i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN)
  rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at b
  omega
 have nn:=vnn i x y.σ.R
 have ar:=vparity i x y.σ d2
 rw[←y.a] at ar
 have mn2:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have dv:=vdvd i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.move_div
 rw[←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
   vmul i x an rn,vmul i x mn2 ff,vpow i x fn,vpow i x ndomN] at dv
 by_cases zr:v4 i x y.σ.R=0
 ·have parity:2*v4 i x y.Δ≤4*v4 i x (p.FF z)+v4 i x (Twin.core47 (f.a z)):=by omega
  by_cases sm:v4 i x (f.a z)≤1
  ·omega
  by_cases two:v4 i x (f.a z)≤3 <;> omega
 omega
theorem moving60 (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)≤D)
 (pos:0<v4 i x (p.BB z)) (ab:v4 i x y.A≤v4 i x y.β):
  4*v4 i x y.Δ+2*v4 i x y.J≤3*v4 i x y.E+4*v4 i x (p.BB z)+4*D:=by
 have nn:=C_ne_zero.mpr y.w.mn
 have ag:=f.an z y.hz
 have aeq:=y.aeq
 rw[y.w.md] at aeq
 have h:=vtri i x (mul_ne_zero (mul_ne_zero nn ag) y.en)
  (pow_ne_zero 4 y.an) (mul_ne_zero ndomN (pow_ne_zero 4 y.bn)) aeq
 rw[vpow i x y.an,vmul i x ndomN (pow_ne_zero 4 y.bn),vpow i x y.bn,
  vmul i x (mul_ne_zero nn ag) y.en,vmul i x nn ag,vconst] at h
 have v:=y.vqa i x
 rw[←y.qeq,vpow i x y.qn] at v
 have d:=vdvd i x y.qn y.qd
 have n:=y.vmb i x
 have j:=y.vj i x
 have a:=y.va i x
 have nn0:=vnn i x (f.a z)
 have ll:=vnn i x r.l
 omega
end AbRow
namespace Batch
variable (b:Batch g p i) {z:K} (hz0:z∈b.W)
include hz0
theorem info60 (x:F) (ht:0<v4 i x b.T):
  Cut60.Info (v4 i x (b.row z hz0).J) (v4 i x (b.row z hz0).Δ) (v4 i x b.B)
  (v4 i x r.l) (v4 i x (b.row z hz0).E) (v4 i x (loc (Twin.triple49 (b.row z hz0).D))):=by
 have h:=b.bv z hz0 x ht
 refine ⟨⟨vnn ..,vnn ..,vnn ..,vnn ..⟩,(b.triple_score50 hz0 x).2,?_,(b.row _ _).j_even i x,?_⟩
 ·intro a
  obtain ⟨m,k⟩:=b.triple_b52 hz0 x ht a
  have bo:=b.extra60 z hz0 x ht
  have yo:=(Twin.vtriple49 i x a).2
  have ev:=(b.row z hz0).vmb i x
  have ll:=vnn i x r.l
  exact ⟨yo,by omega,fun _=>by omega⟩
 ·intro m
  have e:=(b.row z hz0).vmb i x
  have n:=vnn i x (f.b z)
  have l:=vnn i x r.l
  omega
end Batch
namespace Batch
variable (b:Batch g p i) {z:K}
def Ready60 (z:K):Prop:=∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→v4 i x (b.A z)≤v4 i x (b.β z)
theorem external60 (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0):
 v4 i x Ndom=0∧v4 i x g.t=0∧v4 i x (loc (Twin.triple49 (b.row z hz).D))=0 ∧
 v4 i x (p.FF z)≤v4 i x (p.BB z):=by
 have n:=p.fn g _ b.hy
 have f0:=vnn i x (p.FF b.y)
 have t:=vnn i x g.t
 have u:=vnn i x Ndom
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at ht
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=vdvd i x (mul_ne_zero n (b.row z hz).bb) dv
 rw[vmul i x n (b.row z hz).bb] at e
 have h:=(b.triple_score50 hz x).1
 have m:=vnn i x (loc (Twin.triple49 (b.row z hz).D))
 omega
-- The same b valuation makes the parities of E agree throughout the family.
theorem detOdd66 (w:Fin 4→K) (hw:∀j,w j∈b.W)
 (dn:(b.mat w b.A).det≠0) (hz:z∈b.W) (x:F) (h:0<v4 i x b.T)
 (odd:v4 i x (b.row z hz).E%2=1)
 (_tr:v4 i x (loc (Twin.triple49 (b.row z hz).D))=0):
 4*v4 i x (b.row z hz).Δ+2≤4*v4 i x (b.mat w b.A).det+2*v4 i x b.B:=by
 let y:=b.row z hz
 let n:ℤ:=(2*v4 i x y.Δ+1-v4 i x b.B+3)/4
 have cap (j:Fin 4):2*v4 i x y.Δ+1≤4*v4 i x (b.A (w j))+v4 i x b.B:=by
  have a:=(b.row _ (hw j)).vqa i x
  rw[←b.ae (hw j)] at a
  have vz:=y.vmb i x
  have v:=(b.row _ (hw j)).vmb i x
  have he:=vnn i x (b.row _ (hw j)).E
  have hl:=vnn i x r.l
  have d:=vdvd i x y.qn y.qd
  obtain ⟨s1,s2⟩:=b.same z hz _ (hw j) x h
  rw[←y.qeq,vpow i x y.qn] at s2
  have bound:=b.bv _ (hw j) x h
  change v4 i x y.E%2=1 at odd
  omega
 have c (j:Fin 4):At4 i x (b.A (w j)) n:=by
  have:=cap j
  exact (a4 _ _ _).weaken (by unfold n;omega)
 have e:=detA (i:=i) x (b.mat w b.A) n 0 c
  (fun j=> ((a40 i x (C ((w j)^q))).mul (c j)).weaken (by omega))
  (fun j=>a40 i x (b.β (w j)))
  (fun j=>a40 i x (C ((w j)^q)*b.β (w j))) dn
 unfold n y at e;omega

theorem row66 {n:ℕ} (R:Matrix (Fin n) (Fin n) K[X]) (a:Fin n) {q₀:ℤ}
 (x:F) (e:∀j,At4 i x (R a j) q₀):At4 i x R.det q₀:=by
 rw[Matrix.det_apply']
 apply Batch.sumA
 intro σ _
 let c:Fin n→ℤ:=fun j=>if j=a then q₀ else 0
 have h:=Order60.prodA (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>c (σ j))
  (by
   intro j _
   unfold c
   split
   ·rename_i h;rw[h];exact e j
   exact a40 i x (R (σ j) j))
 rw[Equiv.sum_comp σ] at h
 simp only[c,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
 simpa only[zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul h

theorem select4_66 (w:Fin 4→K) (dn:(b.mat w b.A).det≠0) (hz:z∈b.W)
 (x:F) (idx:Fin 4) (he:w idx=z):
 min (v4 i x (b.row z hz).A) (v4 i x (b.row z hz).β)≤v4 i x (b.mat w b.A).det:=by
 rw[←b.ae hz,←b.βe hz]
 apply row66 (b.mat w b.A) idx x _ dn
 intro j
 fin_cases j<;>simp[mat,he,-map_pow]
 ·exact (a4 i x (b.A z)).weaken (min_le_left ..)
 ·exact ((a40 i x (C (z^q))).mul (a4 i x (b.A z))).weaken (by omega)
 ·exact (a4 i x (b.β z)).weaken (min_le_right ..)
 ·exact ((a40 i x (C (z^q))).mul (a4 i x (b.β z))).weaken (by omega)

theorem point4 (hz:z∈b.W) (ready:b.Ready60 z)
 (w:Fin 4→K) (hw:∀j,w j∈b.W) (hit:∃j,w j=z) (dn:(b.mat w b.A).det≠0) (x:F):
 let y:=b.row z hz
 2*v4 i x y.J+4*v4 i x y.Δ+19*v4 i x (loc (Twin.triple49 y.D))≤
 4*v4 i x (b.mat w b.A).det+2*v4 i x b.B+3*v4 i x r.l+3*v4 i x y.E+4*v4 i x (p.BB z)+
  2*v4 i x (Twin.core47 (f.a z)):=by
 intro y
 have cg:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x (b.mat w b.A).det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 by_cases h:0<v4 i x b.T
 ·have pay:2*v4 i x y.J+4*v4 i x y.Δ+19*v4 i x (loc (Twin.triple49 y.D))≤
   4*v4 i x (b.mat w b.A).det+2*v4 i x b.B+3*v4 i x r.l+3*v4 i x y.E:=by
   apply Cut60.four66 (b.info60 hz x h)
   ·exact fun _=>b.det_v w hw dn hz x h
   ·exact fun odd tt=>b.detOdd66 w hw dn hz x h odd tt
   intro hi
   change 1+v4 i x y.E<v4 i x y.J at hi
   have N:=vnode i x
   have bv:=b.bv z hz x h
   have tr:=vnn i x (loc (Twin.triple49 y.D))
   have high:v4 i x Ndom+v4 i x y.E<v4 i x y.J:=by clear * - N hi;omega
   by_cases tt:0<v4 i x (loc (Twin.triple49 y.D))
   ·obtain ⟨L,n,eq,fd,dd⟩:=b.triple_det51 w hw dn hz x tt
    have hh:=y.high i x high n fd dd
    have tu:=(Twin.vtriple49 i x tt).2
    unfold y at *
    clear * - bv hh tu eq;omega
   obtain ⟨fd,dd⟩:=b.det_clear w hw z
   have hh:=y.high i x high dn fd dd
   unfold y at *
   clear * - bv tr tt hh;omega
  omega
 have t0:v4 i x b.T=0:=by omega
 obtain ⟨nm,nt,tr,hf⟩:=b.external60 hz x t0
 change v4 i x (loc (Twin.triple49 y.D))=0 at tr
 by_cases ff:0<v4 i x (p.FF z)
 ·have ab:=ready x t0 ff
  rw[b.ae hz,b.βe hz] at ab
  obtain ⟨idx,he⟩:=hit
  have row:=b.select4_66 w dn hz x idx he
  have h1:=y.moving60 i x nt nm row (lt_of_lt_of_le ff hf) ab
  omega
 have h1:=y.moving i x nt nm (p.fn g _ y.hz)
 omega
theorem cheap60 (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 let c:ℤ:=(Twin.core47 (f.a z)).natDegree
 c+d≤(b.κ:ℤ)-r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1189100*(r.l.natDegree:ℤ)-1098466*(y.D.n3:ℤ)-78933*d<288003000000:=by
 intro y d c
 have un:=y.unpaid
 unfold FourthRow47 at un
 have core:=Twin.deggcd47 _ y.D.g2_ne_zero
 have ca:=(degABC y.D).1
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at ca same
 norm_num[wY] at lo ca same
 unfold c d
 rw[y.a]
 omega
theorem cheap63 (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+8*y.D.n3≤7*(b.κ:ℤ)+r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1175133*(r.l.natDegree:ℤ)-1103560*(y.D.n3:ℤ)-85519*d<285700000000:=by
 intro y d
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at same
 norm_num[wY] at lo same
 unfold d
 constructor
 ·have ev:=y.w.even60
  have eq63:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  omega
 by_contra h
 apply y.nop63
 unfold CrossObjective6430
 iterate 9 right
 left
 iterate 6 right
 left
 have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional y.D)
 omega
theorem cheap64 (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+8*y.D.n3≤7*(b.κ:ℤ)+r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1162566*(r.l.natDegree:ℤ)-1100485*(y.D.n3:ℤ)-89951*d<284226000000:=by
 intro y d
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at same
 norm_num[wY] at lo same
 unfold d
 constructor
 ·have ev:=y.w.even60
  have eq63:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  omega
 by_contra h
 apply y.nop63
 unfold CrossObjective6430
 iterate 9 right
 left
 iterate 8 right
 have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional y.D)
 omega
theorem det_bound60 (w:Fin 4→ K) (hw:∀j,w j∈b.W) {z:K} (hz:z∈b.W)
  (maxb:∀j,(b.β (w j)).natDegree≤(b.β z).natDegree) :
  4*(b.mat w b.A).det.natDegree+4194326+16*(b.row z hz).D.n3≤16*b.κ+8*(b.β z).natDegree:=by
 obtain ⟨j,_,ge⟩:=Finset.exists_max_image Finset.univ (fun j=>(b.u (w j)).natDegree) Finset.univ_nonempty
 have cap:=b.det_max54 w hw _ _ (fun u=>ge u (Finset.mem_univ u)) (maxb)
 have h:=(b.row _ (hw j)).uprice54 b.k
 have eq:(b.row _ (hw j)).D.n3=(b.row z hz).D.n3:=by
  unfold KerD45Data.n3
  rw[b.orders _ (hw j) z hz]
 rw[eq,b.sameκ _ (hw j),←b.ue (hw j)] at h
 clear * - cap h
 omega
theorem four_zero {U:Finset K} (hU:U⊆b.W) (ready:∀z∈U,b.Ready60 z)
 (w:Fin 4→K) (hw:∀j,w j∈U):(b.mat w b.u).det=0:=by
 have ww:=fun j=>hU (hw j)
 rw[b.shear w ww]
 by_contra dn
 obtain ⟨idx,_,maxb⟩:=Finset.exists_max_image Finset.univ (fun j=>(b.β (w j)).natDegree) Finset.univ_nonempty
 let z:=w idx
 have hz:z∈U:=hw idx
 let y:=b.row z (hU hz)
 let T:=loc (Twin.triple49 y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.point4 (hU hz) (ready z hz) w ww ⟨idx,rfl⟩ dn x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw[Twin.triple_degree49] at tr
 have vg:=vSum i (b.mat w b.A).det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 have bound:=b.det_bound60 w ww (hU hz) (fun j=>maxb j (Finset.mem_univ _))
 have localbd:4*(b.β z).natDegree+r.l.natDegree≤b.κ+y.E.natDegree:=by
  rw[b.βe (hU hz)]
  change 4*y.β.natDegree+_≤_
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
  have bd:=natDegree_derivative_le (f.a z*y.E)
  rw[←bp,natDegree_pow] at bd
  have deg:=(degABC y.D).1
  rw[←y.a] at deg
  have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z (hU hz)
  have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
  omega
 have pay:=(b.meas z (hU hz)).four60 (b.cheap60 (hU hz)).1 (by positivity) (b.cheap60 (hU hz)).2 (b.cheap63 (hU hz)).2 (by unfold y at localbd;omega)
 unfold y at *
 omega
end Batch
section
open Order60
namespace Batch
variable (b:Batch g p i) {z:K}
section
def real60 (a:Fin 6) (d:Bool):Prop:=a≠5∨d=false
def Shape (R:Six) (d:Bool):Prop:=∀j,real60 j d→∃z∈b.W,R j=pt (b.A z) (b.β z) (C (z^q))
theorem amounts60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.triple49 y.D))
 ∃n:ℤ,u≤n∧2*v4 i x y.Δ+5*u≤4*n+v4 i x b.B ∧
  ∀z∈b.W,At4 i x (b.A z) n∧At4 i x (b.β z) u:=by
 intro y u
 let n:=max u ((2*v4 i x y.Δ+5*u-v4 i x b.B+3)/4)
 refine ⟨n,le_max_left ..,by unfold n;omega,?_⟩
 intro w hw
 have e:=b.inside52 hz hw x ht
 change 2*v4 i x y.Δ+5*u≤_ at e
 by_cases t:0<u
 ·have h:=b.triple_row53 hz hw x t
  have:= (Twin.vtriple49 i x t).2
  change u=1 at this
  constructor<;>intro nz<;>unfold n at *<;>omega
 have a:=vnn i x (b.A w)
 have b1:=vnn i x (b.β w)
 constructor<;>intro nz<;>unfold n at *<;>omega
theorem low60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (fit:b.Shape R d) (dn:R.det≠0):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.triple49 y.D))
 5*u≤v4 i x R.det ∧
 (d=false→6*v4 i x y.Δ+27*u≤4*v4 i x R.det+3*v4 i x b.B) ∧
 4*v4 i x y.Δ+18*u≤4*v4 i x R.det+2*v4 i x b.B:=by
 intro y u
 obtain ⟨n,un,c,e⟩:=b.amounts60 hz x ht
 change u≤n at un
 change 2*v4 i x y.Δ+5*u≤_ at c
 have u0:0≤u:=vnn ..
 let a:Fin 6→ℤ:=fun j=>if j=5 then -(if d then n else 0) else 0
 have ge:∀j k,At4 i x (R j k) ((if k.val<3 then n else u)+a j):=by
  intro j k
  by_cases h:real60 j d
  ·obtain ⟨w,hw,rw0⟩:=fit j h
   have e0:a j=0:=by unfold a;unfold real60 at h;rcases h with h|h<;>simp[h]
   rw[rw0,e0,add_zero]
   exact pte x _ (e _ hw).1 (e _ hw).2 k
  apply (a40 i x _).weaken
  simp[a,real60] at h ⊢
  simp[h.1,h.2]
  split<;>omega
 have t:=pos6 R x n u a ge dn
 rw[show (∑j,a j)= -(if d then n else 0) by simp[a]] at t
 cases d<;>simp at t ⊢<;>omega
def dual60 (g:s.Square) (p:Parts (s:=s) r):Fin 4→K[X]:=
 ![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
theorem due60 {z:K} (hz:z∈b.W):
 let R:=pt (b.A z) (b.β z) (C (z^q))
 g.t∣(R ⬝ᵥ left6 (dual60 g p))∧g.t∣(R ⬝ᵥ right6 (dual60 g p)):=by
 intro R
 have t:=(b.row z hz).first.1
 rw[←b.ae hz,←b.βe hz] at t
 constructor
 ·convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,left6,dual60,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
 ·convert dvd_mul_of_dvd_left t (C (z^q)) using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,right6,dual60,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
-- The common Wronskian order costs two additional orders at
-- triple sites. The selected row also retains its own E order.
theorem along68 {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let r₀:=v4 i x (loc (Twin.triple49 y.D))
 2*v4 i x y.Δ+4*r₀+v4 i x r.l+v4 i x (b.row w hw).E ≤
   4*v4 i x (b.A w)+v4 i x b.B ∧ 3*r₀≤v4 i x (b.row w hw).E:=by
 intro y r₀
 have same:Twin.triple49 y.D=Twin.triple49 (b.row w hw).D:=by
  unfold Twin.triple49
  rw[show y.D.k=(b.row w hw).D.k from b.orders z hz w hw]
 have te:3*r₀≤v4 i x (b.row w hw).E:=by
  unfold r₀;rw[same];exact (b.triple_score50 hw x).2
 refine ⟨?_,te⟩
 have cap:=b.extra60 w hw x ht
 rw[←same] at cap
 have eq:=(b.row w hw).vqa i x
 rw[←b.ae hw,←(b.same z hz w hw x ht).2,←y.qeq,vpow i x y.qn] at eq
 have hi:v4 i x y.Δ+r₀≤v4 i x y.Q:=by
  by_cases pos:0<r₀
  ·have one:r₀=1:=(Twin.vtriple49 i x pos).2
   rw[one];exact y.w.triple_q52 i x pos
  have d:=vdvd i x y.qn y.qd
  omega
 unfold r₀ at *
 omega

theorem low_row68 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {R:Six} (fit:b.Shape R false) (idx:Fin 6) (atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (dn:R.det≠0) (small:v4 i x (b.row z hz).J≤1+v4 i x (b.row z hz).E):
 let y:=b.row z hz
 8*v4 i x y.J+12*v4 i x y.Δ+76*v4 i x (loc (Twin.triple49 y.D))≤
 8*v4 i x R.det+12*v4 i x b.B+14*v4 i x r.l+7*v4 i x y.E:=by
 intro y
 let u:=v4 i x (loc (Twin.triple49 y.D))
 let n:=max u ((2*v4 i x y.Δ+7*u-v4 i x b.B+3)/4)
 have cn:u≤n:=le_max_left ..
 have cu:0≤u:=vnn ..
 have ca (w:K) (hw:w∈b.W):n≤v4 i x (b.A w):=by
  have h:=b.along68 hz hw x ht
  have ll:=vnn i x r.l
  change 2*v4 i x y.Δ+4*u+v4 i x r.l+_≤_ ∧ 3*u≤_ at h
  have hv:u≤v4 i x (b.A w):=by
   by_cases pos:0<u
   ·have:= (b.triple_row53 hz hw x pos).2.1
    have one:u=1:=(Twin.vtriple49 i x pos).2
    omega
   exact (not_lt.mp pos).trans (vnn ..)
  unfold n
  omega
 have cb (w:K) (hw:w∈b.W):u≤v4 i x (b.β w):=by
  by_cases pos:0<u
  ·have:= (b.triple_row53 hz hw x pos).2.2
   have one:u=1:=(Twin.vtriple49 i x pos).2
   omega
  exact (not_lt.mp pos).trans (vnn ..)
 let U:=v4 i x (b.A z)
 let V:=v4 i x (b.β z)
 let δ:=min (U-n) (V-u)
 have col:∀j k,At4 i x (R j k) ((if k.val<3 then n else u)+(if j=idx then δ else 0)):=by
  intro j k
  by_cases hj:j=idx
  ·rw[hj,atidx,if_pos rfl]
   apply (pte x _ (a4 i x (b.A z)) (a4 i x (b.β z)) k).weaken
   unfold δ U V
   split<;>omega
  obtain ⟨w,hw,e⟩:=fit j (.inr rfl)
  rw[e,if_neg hj,add_zero]
  exact pte x _ ((a4 i x (b.A w)).weaken (ca w hw)) ((a4 i x (b.β w)).weaken (cb w hw)) k
 have bill:=pos6 R x n u (fun j=>if j=idx then δ else 0) col dn
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at bill
 have vb:=y.common_order68 i x
 have vb':(v4 i x y.E+2)/4≤V:=by
  unfold V;rw[b.βe hz];exact vb.2 y.bn
 exact Cut60.low68 (b.info60 hz x ht) small n U V cn (by unfold n;omega)
  (ca z hz) (b.along68 hz hz x ht).1 (cb z hz) (by omega) bill
theorem pos_dual60 (hz:z∈b.W) (x:F):
  ∃j:Fin 4,dual60 g p j≠0∧∀k,At4 i x (dual60 g p k) (v4 i x (dual60 g p j)):=by
 let V:=(Finset.univ.filter fun j=>dual60 g p j≠0)
 have ne:V.Nonempty:=by
  by_contra n
  have e (j:Fin 4):dual60 g p j=0:=by
   by_contra h
   exact n ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have a:p.A 0=0:=e 2
  have c:p.A 1=0:=e 3
  exact p.fn g z (b.sub hz) (by simp[Parts.FF,part,a,c])
 obtain ⟨j,hj,mi⟩:=Finset.exists_min_image V (fun j=>v4 i x (dual60 g p j)) ne
 exact ⟨j,(Finset.mem_filter.mp hj).2,fun k h=>mi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
theorem due68 {z:K} (hz:z∈b.W) (x:F):
 let y:=b.row z hz
 let R:=pt (b.A z) (b.β z) (C (z^q))
 let n:=v4 i x g.t+(v4 i x y.E+2)/4
 At4 i x (R ⬝ᵥ left6 (dual60 g p)) n∧At4 i x (R ⬝ᵥ right6 (dual60 g p)) n:=by
 intro y R n
 have t:=(b.row z hz).project68 i x
 rw[←b.ae hz,←b.βe hz] at t
 constructor
 ·convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,left6,dual60,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
 ·have h:=((a40 i x (C (z^q))).mul t)
  rw[zero_add] at h
  convert h using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,right6,dual60,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
theorem high_row68 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {R:Six} (fit:b.Shape R false) (idx:Fin 6) (atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (dn:R.det≠0) (hi:1+v4 i x (b.row z hz).E<v4 i x (b.row z hz).J):
 let y:=b.row z hz
 8*v4 i x y.J+12*v4 i x y.Δ+76*v4 i x (loc (Twin.triple49 y.D))≤
 8*v4 i x R.det+12*v4 i x b.B+14*v4 i x r.l+7*v4 i x y.E:=by
 intro y
 let u:=v4 i x (loc (Twin.triple49 y.D))
 let b₀:=(v4 i x y.E+2)/4
 let δ:=u-b₀
 have u0:0≤u:=vnn ..
 have u1:u≤1:=by
  by_cases pos:0<u
  ·exact (Twin.vtriple49 i x pos).2.le
  omega
 obtain ⟨j,nj,lo⟩:=b.pos_dual60 hz x
 let c:=dual60 g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF z) m:=by
  exact (lo 2).add (((a40 i x (C (z^q))).mul (lo 3)).weaken (by change m≤0+m;omega))
 have d0:At4 i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,dual60,Parts.dd,Square.hz,Parts.BB,part];ring]
  exact (lo 0).add (((a40 i x (C (z^q))).mul (lo 1)).weaken (by change m≤0+m;omega))
 have zl:0<u→v4 i x r.l=0:=by
  intro pos
  have t:=Twin.low_zero52 i x pos
  rwa[←y.lh] at t
 have entry:∀a k,At4 i x (R a k) (u-(if a=idx then δ else 0)):=by
  intro a k
  by_cases ai:a=idx
  ·rw[ai,atidx,if_pos rfl,show u-δ=b₀ by unfold δ;omega,b.ae hz,b.βe hz]
   have t:=y.common_order68 i x
   simpa using (pte x (C (z^q)) t.1 t.2 k)
  rw[if_neg ai,sub_zero]
  obtain ⟨w,hw,wrow⟩:=fit a (.inr rfl)
  rw[wrow]
  by_cases pos:0<u
  ·obtain ⟨_,aa,bb⟩:=b.triple_row53 hz hw x pos
   apply (pte x _ (a4 i x (b.A w)) (a4 i x (b.β w)) k).weaken
   split<;>omega
  exact (a40 i x _).weaken (by omega)
 have hn:0≤h:=le_max_left ..
 have reserve:2*h+4*u+b₀-u≤v4 i x R.det:=by
  by_cases h0:h=0
  ·have col:∀a k,At4 i x (R a k) ((if k.val<3 then u else u)+(if a=idx then -δ else 0)):=by
    intro a k;exact (entry a k).weaken (by split_ifs<;>omega)
   have p0:=pos6 R x u u (fun a=>if a=idx then -δ else 0) col dn
   simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at p0
   unfold δ at p0
   omega
  have hm:h+m=v4 i x g.t:=by unfold h at *;omega
  have ok:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-(if a=idx then δ else 0)) ∧
    At4 i x (R a ⬝ᵥ right6 c) (h+m-(if a=idx then δ else 0)):=by
   intro a
   by_cases ha:a=idx
   ·rw[ha,atidx,if_pos rfl,hm]
    have t:=b.due68 hz x
    exact ⟨t.1.weaken (by change _≤v4 i x g.t+b₀;unfold δ;omega),
      t.2.weaken (by change _≤v4 i x g.t+b₀;unfold δ;omega)⟩
   obtain ⟨w,hw,k⟩:=fit a (.inr rfl)
   rw[k,hm,if_neg ha,sub_zero]
   obtain ⟨p1,p2⟩:=b.due60 hw
   exact ⟨fun n=>vdvd i x n p1,fun n=>vdvd i x n p2⟩
  have p0:=pivot (i:=i) (m:=m) (h:=h) (y:=u) (δ:=δ) idx x R dn c j nj rfl ok entry
  unfold δ at p0
  omega
 apply Cut60.high68 (b.info60 hz x ht) hi zl h hn reserve
 have bv:=b.extra60 z hz x ht
 by_cases h0:h=0
 ·rw[if_pos h0]
  have a:=y.high60 i x hi f0 d0
  unfold h m c u y at *
  clear * - bv a
  omega
 rw[if_neg h0]
 have a:=y.high67 i x hi f0 d0 (show u≤h by omega)
 unfold h m c u y at *
 clear * - bv a
 omega
theorem hi60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (fit:b.Shape R d) (dn:R.det≠0)
 (hi:1+v4 i x (b.row z hz).E<v4 i x (b.row z hz).J):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.triple49 y.D))
 let v:=4*v4 i x y.Δ+2*v4 i x y.J
 let e:=v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E
 (d=false→v+11*u≤2*v4 i x R.det+e)∧v+13*u≤4*v4 i x R.det+e:=by
 intro y u v e
 obtain ⟨j,nj,lo⟩:=b.pos_dual60 hz x
 let c:=dual60 g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF z) m:=by
  exact (lo 2).add (((a40 i x (C (z^q))).mul (lo 3)).weaken (by change m≤0+m;omega))
 have d0:At4 i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,dual60,Parts.dd,Square.hz,Parts.BB,part];ring]
  exact (lo 0).add (((a40 i x (C (z^q))).mul (lo 1)).weaken (by change m≤0+m;omega))
 -- At a triple site two powers paid for in the common divisor are
 -- available in addition to the pointwise order of the row.
 have cost:v+2*u≤4*h+e:=by
  have bv:=b.extra60 z hz x ht
  have t:=y.high60 i x hi f0 d0
  unfold v h e u
  unfold y at *
  clear * - bv t
  omega
 have low:= (b.low60 hz x ht fit dn).1
 change 5*u≤_ at low
 have u0:0≤u:=vnn ..
 have u1:u≤1:=by
  by_cases pos:0<u
  ·exact (Twin.vtriple49 i x pos).2.le
  omega
 by_cases small:h<u
 ·have ds:d=false→6*u≤v4 i x R.det:=by
   intro d0
   obtain ⟨n,un,_,rows⟩:=b.amounts60 hz x ht
   change u≤n at un
   have p0:=pos6 R x n u (fun _=>0) (i:=i) (by
    intro j k
    obtain ⟨w,hw,eq⟩:=fit j (.inr d0)
    rw[eq,add_zero]
    exact pte x _ (rows _ hw).1 (rows _ hw).2 k) dn
   simp at p0;omega
  constructor
  ·intro hd;have:=ds hd;omega
  omega
 have cost67:v+3*u≤4*h+e:=by
  have bv:=b.extra60 z hz x ht
  have t:=y.high67 i x hi f0 d0 (le_of_not_gt small)
  unfold v h e u
  unfold y at *
  clear * - bv t
  omega
 let δ:=if d then h else 0
 have hn:0≤h:=le_max_left ..
 have ok:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-(if a=5 then δ else 0)) ∧
   At4 i x (R a ⬝ᵥ right6 c) (h+m-(if a=5 then δ else 0)):=by
  intro a
  have e0:=atLR (i:=i) x c lo (R a)
  by_cases ar:real60 a d
  ·obtain ⟨w,hw,k⟩:=fit a ar
   rw[k] at e0 ⊢
   obtain ⟨p1,p2⟩:=b.due60 hw
   have t0:0≤ if a=5 then δ else 0:=by unfold δ;split_ifs<;>omega
   constructor
   ·intro ne
    have l:m≤_:=e0.1 ne
    have a:=vdvd i x ne p1
    unfold h;omega
   intro ne
   have l:m≤_:=e0.2 ne
   have a:=vdvd i x ne p2
   unfold h;omega
  simp[real60] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2],add_sub_cancel_left]
  exact e0
 obtain ⟨n,un,_,rows⟩:=b.amounts60 hz x ht
 change u≤n at un
 have entry:∀a k,At4 i x (R a k) (u-(if a=5 then δ else 0)):=by
  intro a k
  by_cases ar:real60 a d
  ·obtain ⟨w,hw,k0⟩:=fit a ar
   rw[k0]
   apply (pte x _ (rows w hw).1 (rows w hw).2 k).weaken
   change u-_≤ if k.val<3 then n else u
   unfold δ;split_ifs<;>omega
  simp[real60] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2]]
  exact (a40 i x _).weaken (by omega)
 have q:=pivot (i:=i) (m:=m) (h:=h) (y:=u) (δ:=δ) 5 x R dn c j nj rfl ok entry
 clear * - q cost67 u0 small δ hn
 unfold δ at *
 cases d<;>simp at *<;>omega
end
section
def su60 (R:Six) (d:Bool):Prop:=∀j,j≠5∨d=false→∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q))
theorem switch60 (R:Six) (d:Bool) (h:b.su60 R d):
 ∃L:Six,L.det=R.det∧∀j,j≠5∨d=false→∃z∈b.W,L j=pt (b.A z) (b.β z) (C (z^q)):=by
 let L:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 3
 let M:=L.updateCol 1 fun j=>L j 1+b.k.m • L j 4
 have d0:L.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 6)≠3) _
 have d1:M.det=L.det:=Matrix.det_updateCol_add_smul_self L (by decide:(1:Fin 6)≠4) b.k.m
 have d2:=Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 6)≠5) b.k.m
 refine ⟨_,d2.trans (d1.trans d0),?_⟩
 intro j hj
 obtain ⟨w,hw,e⟩:=h j hj
 refine ⟨w,hw,?_⟩
 funext k
 fin_cases k<;>simp[M,L,e,b.au hw,pt,-map_pow]<;>ring
-- The degrees of the middle polynomial and the Wronskian agree
-- throughout the batch. Thus the order of the E degrees agrees with
-- the order of the beta degrees, including ties.
private theorem price_nat68 {Q L E N A B U T:ℕ}
 (q:Q+L+E=N+2*A) (m:2*N=B+L+E) (d:4*A=2097152+4*U) (h:2*Q=T):
 2097152+4*U+B=T+L+E:=by omega
private theorem price_row68 (y:AbRow g p z) (k:Root4):
 2097152+4*y.β.natDegree+(f.b z).natDegree=
 (f.a z*(f.H*f.b z)).derivative.natDegree+r.l.natDegree+y.E.natDegree:=by
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (AbRow.low (r:=r))) y.en,
   natDegree_mul y.qn (AbRow.low (r:=r)),natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have m:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.b_ne (AbRow.low (r:=r))) y.en,
  natDegree_mul y.b_ne (AbRow.low (r:=r))] at m
 have h:=congrArg natDegree y.qeq
 rw[natDegree_pow] at h
 exact price_nat68 q m (y.bcaps k).2.2 h
theorem common68 {z w:K} (hz:z∈b.W) (hw:w∈b.W)
 (big:(b.β w).natDegree≤(b.β z).natDegree):
 (b.row w hw).E.natDegree≤(b.row z hz).E.natDegree:=by
 have price (x:K) (hx:x∈b.W) :
    2097152+4*(b.β x).natDegree+(f.b x).natDegree=
    (f.a x*(f.H*f.b x)).derivative.natDegree+r.l.natDegree+(b.row x hx).E.natDegree:=by
  rw[b.βe hx]
  exact price_row68 (b.row x hx) b.k
 obtain ⟨bb,qq⟩:=b.stable68 z hz w hw
 have fz:=price z hz
 have fw:=price w hw
 clear * - fz fw bb qq big
 omega
private theorem umax_row68 (y:AbRow g p z) (k:Root4):
 4*(y.u k).natDegree≤cost y.D+y.E.natDegree+3:=by
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
 have bd:=natDegree_derivative_le (f.a z*y.E)
 rw[←bp,natDegree_pow] at bd
 have deg:=(degABC y.D).1
 rw[←y.a] at deg
 have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 have dn:Ndom.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have lo:y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[←lo,natDegree_pow] at u
 have ma:(Ndom.derivative*f.a z*y.E).natDegree≤(f.a z*y.E).natDegree:=by
  rw[mul_assoc]
  exact natDegree_mul_le.trans (by rw[dn,zero_add])
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 exact u.trans (max_le (by omega) (by omega))
theorem umax68 {z w:K} (hz:z∈b.W) (hw:w∈b.W)
 (big:(b.β w).natDegree≤(b.β z).natDegree):
 4*(b.u w).natDegree+r.l.natDegree≤b.κ+(b.row z hz).E.natDegree+3:=by
 let y:=b.row w hw
 have hm:y.E.natDegree≤(b.row z hz).E.natDegree:=b.common68 hz hw big
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ w hw
 have uu:=umax_row68 y b.k
 rw[b.ue hw]
 change 4*(y.u b.k).natDegree+r.l.natDegree≤b.κ+(b.row z hz).E.natDegree+3
 clear * - uu hm st
 omega
theorem max6 (R:Six) (fit:b.su60 R false) (hz:z∈b.W)
 (maxb:∀j,(R j 3).natDegree≤(b.β z).natDegree):
 ∃U:ℕ,4*U+r.l.natDegree≤b.κ+(b.row z hz).E.natDegree+3∧
  4*U+2097163+8*(b.row z hz).D.n3≤8*b.κ ∧
  R.det.natDegree≤3*U+3*(b.β z).natDegree:=by
 obtain ⟨idx,_,ge⟩:=Finset.exists_max_image Finset.univ (fun j=>(R j 0).natDegree) Finset.univ_nonempty
 obtain ⟨w,hw,eq⟩:=fit idx (.inr rfl)
 have mb:=maxb idx
 rw[eq] at mb
 have hi:=b.umax68 hz hw mb
 have h:=(b.row w hw).uprice54 b.k
 have same:(b.row w hw).D.n3=(b.row z hz).D.n3:=by
  unfold KerD45Data.n3
  rw[b.orders w hw z hz]
 rw[same,b.sameκ w hw,←b.ue hw] at h
 refine ⟨_,hi,h,?_⟩
 let a:Fin 6→ℕ:=fun _=>0
 let c:Fin 6→ℕ:=fun k=>if k.val<3 then (b.u w).natDegree else (b.β z).natDegree
 have d:=det_deg R a c (by
  intro j k
  obtain ⟨v,hv,e⟩:=fit j (.inr rfl)
  have bm:=maxb j
  have gm:=ge j (Finset.mem_univ _)
  rw[e] at bm
  rw[e,eq] at gm
  rw[e,show a j=0 from rfl,zero_add]
  exact ptd _ _ _ _ _ gm bm (natDegree_C _) k)
 simp[a,c,Fin.sum_univ_succ] at d
 omega
theorem bound5 (R:Six) (fit:b.su60 R true) (hz:z∈b.W)
 (maxb:∀w∈b.W,(b.β w).natDegree≤(b.β z).natDegree)
 (W:ℕ) (u:∀k,(R 5 k).natDegree≤2*W):
 R.det.natDegree≤3*113411+2*(b.β z).natDegree+2*W:=by
 let B:=(b.β z).natDegree
 let a:Fin 6→ℕ:=fun j=>if j=5 then 2*W else B
 let c:Fin 6→ℕ:=fun k=>if k.val<3 then 113411-B else 0
 have ub:B≤113411:=b.βdg hz
 have d:=det_deg R a c (by
  intro j k
  by_cases t:j=5
  ·subst j;exact (u k).trans (by simp[a])
  obtain ⟨v,hv,e⟩:=fit j (.inl t)
  rw[e]
  refine (ptd _ _ _ _ _ (b.udg hv) (maxb _ hv) (natDegree_C _) k).trans ?_
  change (if k.val<3 then 113411 else B)≤a j+c k
  simp[a,c,t];split<;>omega)
 simp only[Fin.sum_univ_succ] at d
 simp[a,c] at d
 unfold B at *
 omega
end
section
theorem point5 (hz:z∈b.W) {R:Six} (fit:b.Shape R true) (dn:R.det≠0) (x:F):
 let y:=b.row z hz
 2*v4 i x y.J+4*v4 i x y.Δ+33*v4 i x (loc (Twin.triple49 y.D))≤
 4*v4 i x R.det+5*v4 i x b.B+4*v4 i x r.l+3*v4 i x y.E+8*v4 i x (p.BB z)+2*v4 i x (Twin.core47 (f.a z)):=by
 intro y
 have cg:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Twin.triple49 y.D))
 by_cases h:0<v4 i x b.T
 ·have pay:=Cut60.four (D:=v4 i x R.det) (b.info60 hz x h)
    (fun _=>(b.low60 hz x h fit dn).2.2)
    (fun g0=>by have h0:=(b.hi60 hz x h fit dn g0).2;omega)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 obtain ⟨nm,nt,tr0,_⟩:=b.external60 hz x t0
 have j:=y.vj i x
 have h1:=b.outside hz x t0
 unfold y at *
 omega
theorem select6_66 (hz:z∈b.W) {R:Six}
 (hit:∃j,R j=pt (b.A z) (b.β z) (C (z^q))) (dn:R.det≠0) (x:F):
 min (v4 i x (b.row z hz).A) (v4 i x (b.row z hz).β)≤v4 i x R.det:=by
 rw[←b.ae hz,←b.βe hz]
 obtain ⟨j,e⟩:=hit
 apply row66 R j x _ dn
 intro k
 rw[e]
 exact (pte x (C (z^q)) (a4 i x (b.A z)) (a4 i x (b.β z)) k).weaken (by split<;>omega)

theorem point6 (hz:z∈b.W) {R:Six} (fit:b.Shape R false) (hit:∃j,R j=pt (b.A z) (b.β z) (C (z^q))) (dn:R.det≠0) (x:F):
 let y:=b.row z hz
 8*v4 i x y.J+12*v4 i x y.Δ+76*v4 i x (loc (Twin.triple49 y.D))≤
 8*v4 i x R.det+12*v4 i x b.B+14*v4 i x r.l+7*v4 i x y.E+24*v4 i x (p.BB z)+3*v4 i x (Twin.core47 (f.a z)):=by
 intro y
 have cg:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Twin.triple49 y.D))
 by_cases h:0<v4 i x b.T
 ·obtain ⟨idx,k⟩:=hit
  by_cases small:v4 i x y.J≤1+v4 i x y.E
  ·have pay:=b.low_row68 hz x h fit idx k dn small
   unfold y at *
   omega
  have pay:=b.high_row68 hz x h fit idx k dn (not_le.mp small)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 obtain ⟨nm,nt,tr0,_⟩:=b.external60 hz x t0
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub hz)
 have row:=b.select6_66 hz hit dn x
 have h1:=y.moving65 i x nt nm m row
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have h2:=vdvd i x (mul_ne_zero n y.bb) dv
 rw[vmul i x n y.bb] at h2
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at t0
 have h3:=vnn i x (p.FF b.y)
 unfold y at *
 omega
theorem five_deg (R:Six) (fit:b.su60 R true) (dn:R.det≠0) (hz:z∈b.W) {W:ℕ}
 (wu:4*W+2097156+b.B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*b.κ):
 3*113411+2*(b.β z).natDegree+2*W<524288+R.det.natDegree:=by
 obtain ⟨L,eq,ha⟩:=b.switch60 R _ fit
 have d0:L.det≠0:=eq.symm ▸ dn
 let y:=b.row z hz
 let T:=loc (Twin.triple49 y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.point5 hz (R:=L) ha d0 x)
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw[Twin.triple_degree49] at tr
 have vg:=vSum i R.det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 have pay:=(b.meas z hz).five60 (b.cheap60 hz).1 (by positivity) (b.cheap60 hz).2 (by have:=g.tt60;have:=rl60 r;omega) (W:=W) (by omega)
 unfold y at *
 omega
theorem localbd65 (hz:z∈b.W):4*(b.β z).natDegree+r.l.natDegree≤b.κ+(b.row z hz).E.natDegree:=by
  let y:=b.row z hz
  rw[b.βe hz]
  change 4*y.β.natDegree+_≤b.κ+y.E.natDegree
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
  have bd:=natDegree_derivative_le (f.a z*y.E)
  rw[←bp,natDegree_pow] at bd
  have deg:=(degABC y.D).1
  rw[←y.a] at deg
  have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
  omega
theorem six_zero (R:Six) (fit:b.su60 R false):R.det=0:=by
 by_contra dn
 -- Pick an actual row with maximum beta degree, and keep its index after the shear.
 choose w hw hr using (show ∀j,∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q)) from
  fun j=>fit j (.inr rfl))
 obtain ⟨idx,_,big⟩:=Finset.exists_max_image Finset.univ (fun j=>(b.β (w j)).natDegree) Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=hw idx
 have maxb (j:Fin 6):(R j 3).natDegree≤(b.β z).natDegree:=by
  rw[hr j]
  exact big j (Finset.mem_univ _)
 let L₀:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 3
 let M:=L₀.updateCol 1 fun j=>L₀ j 1+b.k.m • L₀ j 4
 let L:=M.updateCol 2 fun j=>M j 2+b.k.m • M j 5
 have eq:L.det=R.det:=by
  have d0:L₀.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 6)≠3) _
  have d1:M.det=L₀.det:=Matrix.det_updateCol_add_smul_self L₀ (by decide:(1:Fin 6)≠4) b.k.m
  exact (Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 6)≠5) b.k.m).trans (d1.trans d0)
 have hl (j:Fin 6):L j=pt (b.A (w j)) (b.β (w j)) (C ((w j)^q)):=by
  funext k
  fin_cases k<;>simp[L,M,L₀,hr j,b.au (hw j),pt,-map_pow]<;>ring
 have ha:b.Shape L false:=fun j _=>⟨w j,hw j,hl j⟩
 have d0:L.det≠0:=eq.symm ▸ dn
 let y:=b.row z hz
 let T:=loc (Twin.triple49 y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.point6 hz (R:=L) ha ⟨idx,hl idx⟩ d0 x)
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw[Twin.triple_degree49] at tr
 have vg:=vSum i R.det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 obtain ⟨U,ub,up,bound⟩:=b.max6 R fit hz maxb
 have localbd:=b.localbd65 hz
 have pay:=(b.meas z hz).six60 (b.cheap60 hz).1 (by positivity) (b.cheap60 hz).2 (b.cheap63 hz).2 (by omega) U (by omega) (by omega)
 unfold y at *
 omega
end
end Batch
end
namespace Batch
variable (b:Batch g p i) {z:K}
theorem pick60 (hq:q=1∨q=2) (H:K[X]) (hn:H≠0) (hd:H.natDegree≤5000000):
 ∃U⊆b.W,2000000000≤U.card∧∀z∈U,∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→(H.map i).eval x≠0:=by
 have ff:Param47 S 2 p.FF:=by
  apply ((Param47.const (S:=S) (p.A 0)).add ((Param47.scalar q).mul (Param47.const (p.A 1)))).mono
  omega
 have ne:b.W.Nonempty:=Finset.card_pos.mp (by have:=b.card;omega)
 obtain ⟨U,sub,sz,same⟩:=Param47.select_v4roots i ff b.sub ne (fun z hz=>p.fn g z (b.sub hz)) H
 have card:=b.card
 refine ⟨U,sub,by omega,?_⟩
 intro z hz x nt pos e
 have hx:x∈(H.map i).roots.toFinset:=Multiset.mem_toFinset.mpr ((mem_roots (mapN i hn)).mpr e)
 have ey:((p.FF b.y).map i).eval x=0:=by
  rw[ff.interpolate (sub.trans b.sub) (by omega) b.y b.hy,Polynomial.map_sum,eval_finsetSum]
  apply Finset.sum_eq_zero
  intro w hw
  have v:0<v4 i x (p.FF w):=by
   unfold v4 mult at pos ⊢;rw[←same z hz w hw x hx];exact pos
  rw[Polynomial.map_mul,eval_mul,(vroot i x (p.fn g w (b.sub (sub hw)))).mp v,mul_zero]
 have ef:=p.fn g b.y b.hy
 have pv:=(vroot i x ef).mpr ey
 have g0:=vnn i x (Ndom*g.t)
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) ef] at nt
 omega
theorem W60 (hz:z∈b.W):
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 W≤1000000∧4*W+2097156+b.B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
 intro W
 have bd (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases w:p.B j=0
  ·have e:=p.bz48 g b.B b.κ b.bn b.vd (b.row z hz)
   rw[w,natDegree_zero];omega
  exact p.bdegree48 g b.B b.κ b.bn b.vd j w
 have d0:=bd 0
 have d1:=bd 1
 have h:=b.cap
 have c:=(b.row z hz).acaps
 have q:=b.sameκ z hz
 unfold W;omega
theorem mdeg60 (k:Root4):k.m.natDegree=524288:=by
 have d:=congrArg natDegree k.eq
 rw[locator_degree] at d
 have b:=natDegree_add_le k.l (k.m^4)
 have u:=k.ln
 rw[natDegree_pow] at b
 have lt:k.l.natDegree<(k.m^4).natDegree:=by rw[natDegree_pow];omega
 rw[natDegree_add_eq_right_of_natDegree_lt lt,natDegree_pow] at d
 omega
end Batch
namespace MuCut60
theorem out (a u e n c:ℤ) (au:4*u≤a+e) (cn:a≤c+1) (ev:c%2=0) (a0:0≤a)
 (nn:0≤n) (ne:e≤2*n) (e0:0≤e) (cu:0≤u) (lo:a+n≤e+1):32*(2*u-n)≤16*u+8*c:=by
 by_cases t:4≤n
 ·by_cases g:4≤a <;> omega
 interval_cases n<;>interval_cases e<;>omega
theorem ins (a b l y u e d r:ℤ) (an:0≤a) (bn:0≤b) (ln:0≤l) (nn:0≤u)
 (hi:2*y+b+l≤a) (ee:(b+l+e)%2=0) (ue:4*u≤a+e) (de:d≤e) (dn:0≤d)
 (de0:(b+l+d)%2=0) (ter:r=0∨(r=1∧2≤b∧3≤d∧(d=3→3≤b))):
  16*y+16*(2*u-e/2)+40*r≤8*b+16*u+32*(2*(a/2)):=by
 rcases ter with s|⟨_,_,_,z⟩
 ·by_cases k:4≤a
  ·omega
  interval_cases a<;>by_cases m:b+l=0<;>omega
 by_cases k:d=3
 ·have:=z k;omega
 omega
theorem global60 (k l v e c:ℤ)
 (p:921067*(k-l)+1189100*l+78933*c≤288003000000+1098466*v)
 (ev:c+2097166+8*v≤7*k+l)
 (mu:910049*(k-l)+1162566*l+89951*c≤284226000000+1100485*v)
 (cross:914481*(k-l)+1175133*l+85519*c≤285700000000+1103560*v)
 (large:5*(2097156+4*v)+6*v≤5*(6*k+4*l+2*e+2000+c)+2*e)
 (q:1000*k+286*l≤312258000+1210*v) (h:e+2097166+8*v≤7*k+l)
 (r:3*v≤e) (cn:0≤c) (ln:0≤l) (vn:0≤v):
 12*k+8*l+4*e+8*c≤4194310+22*v:=by
 linarith

end MuCut60
section
open Order60
namespace Batch
variable (b:Batch g p i)
theorem basis60 (hq:q=1∨q=2) (w:Fin 4→K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0):
 ∃R:Six,b.su60 R true∧∃v:Col,(R.updateRow 5 v).det≠0:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(b.W\Finset.univ.image w).card by
  have c:=Finset.le_card_sdiff (t:=b.W) (s:=Finset.univ.image w)
  have d: (Finset.univ.image w).card≤4:=Finset.card_image_le.trans (by simp)
  have e:=b.card;omega)
 obtain ⟨hz,not⟩:=Finset.mem_sdiff.mp hz
 let a:Fin 6→K:=![w 0,w 1,w 2,w 3,z,z]
 have h4 (j:Fin 4):a (j4 j)=w j:=by fin_cases j<;>rfl
 have aw (j:Fin 6):a j∈b.W:=by fin_cases j<;>simp[a,hw,hz]
 let R:Six:=Matrix.of fun j=>if j=5 then Pi.single 5 1 else pt (b.u (a j)) (b.β (a j)) (C ((a j)^q))
 have row (j:Fin 6) (n:j≠5):R j=pt (b.u (a j)) (b.β (a j)) (C ((a j)^q)):=by
  change (if j=5 then _ else _)=_
  rw[if_neg n]
 refine ⟨R,fun j hj=>⟨a j,aw j,row j (hj.resolve_right (by decide))⟩,?_⟩
 apply Order60.rank R (by rfl) _ (fun j=>C ((a j)^q))
 ·intro j
  rw[h4]
  exact (Mob47.unit_diff hq (show w j≠z by intro e;exact not (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))).ne_zero
 ·intro j ne k
  rw[row j ne]
  fin_cases k<;>norm_num[k4,pt,-map_pow]<;>ring
 ·rw[row 4 (by decide)]
  exact b.βn hz
 rw[show R.submatrix j4 k4=b.mat w b.u by
  ext j k:1
  rw[Matrix.submatrix_apply,row _ (by fin_cases j<;>decide),h4]
  fin_cases k<;>rfl]
 exact nw
theorem js60 (R:Six) (good:b.su60 R true) (v:Col):b.su60 (R.updateRow 5 v) true:=by
 intro j hj
 rw[Matrix.updateRow_ne (hj.resolve_right (by decide))]
 exact good _ hj
theorem fill60 (R:Six) (good:b.su60 R true) (z:K) (hz:z∈b.W):
 (R.updateRow 5 (pt (b.u z) (b.β z) (C (z^q)))).det=0:=by
 apply b.six_zero
 intro j _
 by_cases n:j=5
 ·subst j;exact ⟨z,hz,Matrix.updateRow_self ..⟩
 rw[Matrix.updateRow_ne n]
 exact good j (.inl n)
end Batch
end
namespace Order60
def P (L:Col) (a b:K[X]):K[X]:=b^2*L 0+a*b*L 1+a^2*L 2
def Q (L:Col) (a b:K[X]):K[X]:=b^2*L 3+a*b*L 4+a^2*L 5
def pv (a b:K[X]):Col:=![b^2,a*b,a^2,0,0,0]
def qv (a b:K[X]):Col:=![0,0,0,b^2,a*b,a^2]
def cof (R:Six):Col:=R.transpose.adjugate 5
theorem update (R:Six) (v:Col):(R.updateRow 5 v).det=cof R ⬝ᵥ v:=by
 rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem peq (R:Six) (a b:K[X]):(R.updateRow 5 (pv a b)).det=P (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,pv,P];ring
theorem qeq (R:Six) (a b:K[X]):(R.updateRow 5 (qv a b)).det=Q (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,qv,Q];ring
theorem eq_pt (L:Col) (u β t:K[X]):
 L ⬝ᵥ pt u β t=0↔u*P L t 1=β*Q L t 1:=by
 rw[show L ⬝ᵥ pt u β t=u*P L t 1+β*Q L t 1 by
  simp[dotProduct,Fin.sum_univ_succ,pt,P,Q];ring]
 exact CharTwo.add_eq_zero
def divB (L:Col) (a b:K[X]):Fin 4→K[X]:=
 ![b*L 1+a*L 2,b*L 2,b*L 4+a*L 5,b*L 5]
theorem div_pt (L:Col) (a b u β t:K[X])
 (n:a+t*b≠0) (e:u*P L t 1=β*Q L t 1)
 (p:P L a b=0) (q:Q L a b=0):
 (![u,t*u,β,t*β]:Fin 4→K[X]) ⬝ᵥ divB L a b=0:=by
 apply mul_left_cancel₀ n
 rw[mul_zero]
 simp[divB,dotProduct,Fin.sum_univ_succ,-mul_eq_zero]
 unfold P Q at *
 linear_combination b^2*e-u*p+β*q+
  (u*(a*b*L 1+a^2*L 2+t*a*b*L 2)+β*(b^2*t*L 4+b^2*t^2*L 5+a*b*t*L 5))*CharTwo.two_eq_zero (R:=K[X])
theorem div_zero (L:Col) (a b:K[X]) (n:b≠0) (p:P L a b=0) (q:Q L a b=0)
 (e:divB L a b=0):L=0:=by
 have d2:L 2=0:=(mul_eq_zero.mp (congrFun e 1:b*L 2=0)).resolve_left n
 have d5:L 5=0:=(mul_eq_zero.mp (congrFun e 3:b*L 5=0)).resolve_left n
 have d1:L 1=0:=(mul_eq_zero.mp (show b*L 1=0 by simpa [divB,d2] using congrFun e 0)).resolve_left n
 have d4:L 4=0:=(mul_eq_zero.mp (show b*L 4=0 by simpa [divB,d5] using congrFun e 2)).resolve_left n
 simp[P,Q,d1,d2,d4,d5,n] at p q
 funext j;fin_cases j<;>simp[d1,d2,d4,d5,p,q]
end Order60
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitAbRel60

section UnitAbPencil60
section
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
section
set_option maxHeartbeats 585000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
open Order60
namespace Batch
variable (b:Batch g p i)
theorem rowBound60 (a d:K[X]) (j:Fin 6):
 (pv a d j).natDegree≤2*max a.natDegree d.natDegree∧
 (qv a d j).natDegree≤2*max a.natDegree d.natDegree:=by
 have a0:(a*d).natDegree≤a.natDegree+d.natDegree:=natDegree_mul_le
 fin_cases j<;>simp[pv,qv,natDegree_pow]<;>omega
theorem special60 (R:Six) (good:b.su60 R true):
 let L:=cof R
 let P0:=P L (p.B 0) (p.B 1)
 let Q0:=Q L (p.B 0) (p.B 1)
 let H:=Q0+b.k.m*P0
 H.natDegree≤5000000∧(H=0→P0=0∧Q0=0):=by
 intro L P0 Q0 H
 obtain ⟨z,hz,β⟩:=Finset.exists_max_image b.W (fun z=>(b.β z).natDegree)
   (Finset.card_pos.mp (by have:=b.card;omega))
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 obtain ⟨wd,wu⟩:=b.W60 hz
 have da:=b.bound5 _ (b.js60 R good (pv (p.B 0) (p.B 1))) hz β W
   (fun k=>by rw[Matrix.updateRow_self];exact (rowBound60 (p.B 0) (p.B 1) k).1)
 have db:=b.bound5 _ (b.js60 R good (qv (p.B 0) (p.B 1))) hz β W
   (fun k=>by rw[Matrix.updateRow_self];exact (rowBound60 (p.B 0) (p.B 1) k).2)
 rw[peq] at da;rw[qeq] at db
 change P0.natDegree≤_ at da
 change Q0.natDegree≤_ at db
 change W≤_ at wd
 have kd:=mdeg60 b.k
 constructor
 ·have βd:=b.βdg hz
  apply (natDegree_add_le Q0 (b.k.m*P0)).trans
  have ma:(b.k.m*P0).natDegree≤b.k.m.natDegree+P0.natDegree:=natDegree_mul_le
  omega
 intro v
 have eq:Q0=b.k.m*P0:=CharTwo.add_eq_zero.mp v
 by_cases az:P0=0
 ·simp[eq,az]
 have kn:b.k.m≠0:=by intro e;rw[e,natDegree_zero] at kd;omega
 have nz:(R.updateRow 5 (pv (p.B 0) (p.B 1))).det≠0:=by rw[peq];exact az
 have h:=b.five_deg _ (b.js60 R good (pv (p.B 0) (p.B 1))) nz hz (W:=W) wu
 rw[peq] at h
 change _<524288+P0.natDegree at h
 rw[eq,natDegree_mul kn az,kd] at db
 omega
theorem any60 (R:Six) (good:b.su60 R true) (w:Fin 4→K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0)
 (n:p.B 1≠0) {v:Col} (nz:(R.updateRow 5 v).det≠0):
 Q (cof R) (p.B 0) (p.B 1)+b.k.m*Order60.P (cof R) (p.B 0) (p.B 1)≠0:=by
 intro e
 obtain ⟨a,c⟩:=(b.special60 R good).2 e
 have d:=div_zero (cof R) (p.B 0) (p.B 1) n a c (inj4 (b.mat w b.u) nw (divB (cof R) (p.B 0) (p.B 1)) (by
  funext j
  have h:=b.fill60 R good (w j) (hw j)
  rw[update,eq_pt] at h
  exact div_pt (cof R) (p.B 0) (p.B 1) (b.u (w j)) (b.β (w j)) (C ((w j)^q)) (b.row _ (hw j)).bb h a c))
 apply nz;rw[update,d,zero_dotProduct]
end Batch
end Square
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
open Order60
namespace Batch
variable (b:Batch g p i)
section
theorem root60 {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0) (ff:0<v4 i x (p.FF z)):
 ((p.BB z).map i).eval x=0:=(vroot i x (b.row z hz).bb).mp
  (lt_of_lt_of_le ff (b.external60 hz x ht).2.2.2)
theorem vals60 {z:K} (hz:z∈b.W) (L:Col)
 (eq:b.u z*P L (C (z^q)) 1=b.β z*Q L (C (z^q)) 1)
 (ok:∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→
   ((Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1)).map i).eval x≠0):
 b.Ready60 z:=by
 intro x ht ff
 let φ:K[X]→+*F:=(evalRingHom x).comp (mapRingHom i)
 let t:=C (z^q)
 let D:=Q L t 1+b.k.m*P L t 1
 have b0:φ (p.B 0+t*p.B 1)=0:=b.root60 hz x ht ff
 rw[map_add,map_mul,CharTwo.add_eq_zero] at b0
 have e:φ (Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1))=φ (p.B 1)^2*φ D:=by
  simp only[D,Q,Order60.P,map_add,map_mul,map_pow,map_one,b0]
  ring
 have u:φ D≠0:=by
  intro h;apply ok x ht ff
  exact e.trans (by rw[h,mul_zero])
 have dn:D≠0:=by intro h;rw[h,map_zero] at u;contradiction
 have uv:=vunit i x (p:=D) u
 have dv:b.A z∣b.β z*D:=by
  refine ⟨P L t 1,?_⟩
  rw[b.au hz,add_mul,show b.u z*P L t 1=b.β z*Q L t 1 from eq]
  unfold D;ring
 have h:=vdvd i x (mul_ne_zero (b.βn hz) dn) dv
 rw[vmul i x (b.βn hz) dn,uv,add_zero] at h
 exact h
end
section
theorem clean60 (hq:q=1∨q=2):
 ∃U⊆b.W,2000000000≤U.card∧∀w:Fin 4→K,(∀j,w j∈U)→(b.mat w b.u).det=0:=by
 by_cases aa:∀w:Fin 4→K,(∀j,w j∈b.W)→(b.mat w b.u).det=0
 ·exact ⟨_,Finset.Subset.refl _,by have:=b.card;omega,aa⟩
 push Not at aa
 obtain ⟨w,hw,nw⟩:=aa
 suffices ∃U⊆b.W,2000000000≤U.card∧∀z∈U,b.Ready60 z by
  obtain ⟨U,sub,card,red⟩:=this
  exact ⟨U,sub,card,b.four_zero sub red⟩
 by_cases n:p.B 1=0
 ·have hd:=(b.W60 (hw 0)).1
  have e (z:K):p.BB z=p.B 0:=by simp[Parts.BB,part,n]
  have hn:=(b.row _ (hw 0)).bb
  rw[e] at hn
  obtain ⟨U,sub,sz,a⟩:=b.pick60 hq _ hn (by omega)
  refine ⟨U,sub,sz,fun z hz x ht ff=>?_⟩
  have h:=b.root60 (sub hz) x ht ff
  rw[e] at h;exact (a z hz x ht ff h).elim
 obtain ⟨R,su,v,dv⟩:=b.basis60 hq w hw nw
 have hn:=b.any60 R su w hw nw n dv
 obtain ⟨U,sub,sz,a⟩:=b.pick60 hq _ hn (b.special60 R su).1
 refine ⟨U,sub,sz,fun z hz=>b.vals60 (sub hz) (cof R) ?_ (a z hz)⟩
 have t:=b.fill60 R su z (sub hz)
 rw[update,eq_pt] at t
 exact t
theorem pencil (hq:q=1∨q=2):Nonempty (Pen b):=by
 have gd (z:K) (hz:z∈b.W) (e:K[X]) (da:e∣b.u z) (db:e∣b.β z):e.natDegree≤42320:=by
  rw[b.ue hz] at da
  rw[b.βe hz] at db
  exact ((b.row z hz).ldiv _ _ da db).1
 obtain ⟨U,su,card,d0⟩:=b.clean60 hq
 obtain ⟨V,sub,sz,a,d,c,e,L,eq,k⟩:=mobius_ab47 hq card b.u b.β (fun _ h=>b.βn (su h))
  (fun _ h=>b.udg (su h)) (fun _ h=>b.βdg (su h)) (fun z h=>gd z (su h)) d0
 let M:=fun j=>(L j).natDegree
 obtain ⟨t,_,big⟩:∃t∈Finset.range 42321,24999<(V.filter fun j=>M j=t).card:=by
  by_contra! h
  have g:=Finset.sum_le_sum h
  rw[←Finset.card_eq_sum_card_fiberwise (s:=V) (t:=Finset.range 42321) (f:=M)
    (fun {j} hj=>Finset.mem_range.mpr (by have:=(eq j hj).1;unfold M;omega)),
    Finset.sum_const,Finset.card_range,smul_eq_mul] at g
  omega
 let H:=V.filter fun j=>M j=t
 have hs:H⊆V:=Finset.filter_subset ..
 refine ⟨⟨H,hs.trans (sub.trans su),big,hq,a+b.k.m*c,d+b.k.m*e,c,e,L,fun z hz=>(eq z (hs hz)).1,
  fun z hz w hw=>(Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm,?_,
  fun z hz=>(eq z (hs hz)).2.2,?_⟩⟩
 ·intro z hz
  rw[b.au (su (sub (hs hz))),(eq z (hs hz)).2.1,(eq z (hs hz)).2.2]
  ring
 ·rcases k with ⟨kd,ke⟩|ne
  ·left;simp[kd,ke]
  ·right
   intro h;apply ne
   linear_combination h-b.k.m*c*e*CharTwo.two_eq_zero (R:=K[X])
end
end Batch
end Square
end Span47
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitAbPencil60
end Batch68AbPencil60
