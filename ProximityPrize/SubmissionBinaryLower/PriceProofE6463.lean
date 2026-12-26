import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PointF3263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert2x66
import ProximityPrize.SubmissionBinaryLower.LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.LocalP64At128x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At64x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.PointA3263
import ProximityPrize.SubmissionBinaryLower.BranchE128spread67
import ProximityPrize.SubmissionBinaryLower.BranchE256Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE64Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.FreshE12864
import ProximityPrize.SubmissionBinaryLower.LocalE64At64x65
import ProximityPrize.SubmissionBinaryLower.PointE6463

set_option Elab.async false
section Batch68H16PassP367
set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.dn,b.un,b.ht,b.r0,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p10,b.cor,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,gate.cross13,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,gate.cross3,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·have aff68_0:=prices ⟨20000009500,20000003000,-6727095494,4423509955,9241774152,-5279556026,-3138024102,1319889007,977784751,5000,401241595,6000,-5258374730,2362799398,595444844,0,479433559⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashP16x68pd6d64bc8dd⟩
    norm_num[Line53.total,Line53.offset] at aff68_0
    exfalso
    linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.un,b.ht,b.r0,b.r3,b.r6,gate.cross15,band.cap,band.cc,band.xx,fit.volume,fee,row,h1,h2,h4,h5,h7,aff68_0]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,gate.cross13,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.cross3,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·have aff68_0:=prices ⟨20000009500,20000003000,-6727095494,4423509955,9241774152,-5279556026,-3138024102,1319889007,977784751,5000,401241595,6000,-5258374730,2362799398,595444844,0,479433559⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashP16x68pd6d64bc8dd⟩
    norm_num[Line53.total,Line53.offset] at aff68_0
    exfalso
    linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.un,b.ht,b.r0,b.r3,b.r6,gate.cross15,band.cap,band.cc,band.xx,fit.volume,fee,mn,row,h1,h2,h4,h5,h7,aff68_0]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68H16PassP367

section Batch68PriceProofF3263
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p2:=prices ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have new0:=prices ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF32_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF32_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,fit65.volume,band.cap,band.cc,p2,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,mn,band.cap,band.cc,p2,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,p2,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p2,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,mn,band.cap,band.cc,p2,new1,fee,layer]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,p2,new0,fee,layer]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,mn,band.cc,band.xx,p2,new0,new1,fee,layer]
   ·rw[max_eq_right cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,fit65.range,mn,band.cap,band.cc,p2,new1,fee,cut,layer]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p2,new0,fee,cut,layer]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,fit65.range,mn,band.cc,band.xx,p2,new0,new1,fee,cut,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,u0,mn,band.cap,band.cc,p2,new1,jn,lm,gn,gm,failure,fee,layer]
    ·left;linarith only[b.n0,b.n1,b.p15,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r4,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p2,new0,jn,ln,gn,gm,failure,fee,layer]
    ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,new0,new1,jn,ln,gn,gm,failure,fee,layer]
   ·rw[max_eq_right cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·left;linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,mn,band.cap,band.cc,p2,new1,jn,lm,gn,gm,failure,fee,cut,layer]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.sn,b.hb,b.r4,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p2,new0,jn,ln,gn,gm,failure,fee,cut,layer]
    ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r4,u0,mn,band.cc,band.xx,p2,new0,new1,jn,ln,gn,gm,failure,fee,cut,layer]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,band.cap,band.cc,band.xx,p2,new0,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p15,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,p2,new1,jt,ln,lm,gn,failure,fee,cut]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofF3263

section Batch68PriceProofE3263
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeE32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin185:=prices ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32spread2x66⟩⟩
  have coin237:=prices ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p1⟩⟩
  have coin240:=prices ⟨56024,38811,-55071,21518,24385,-31137,-27847,185,9791,64197,1000,6226,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y62⟩⟩
  norm_num[Line53.total,Line53.offset] at coin185 coin237 coin240
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p1:=prices ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p1⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨13440243269,9279136093,-23096053620,6222109502,5325922668,-2766965455,-6699838619,485304092,1851649309,5992779035,36803891,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p3⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  have p4:=prices ⟨56024,38811,-55071,21518,24385,-31137,-27847,185,9791,64197,1000,6226,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y62⟩⟩
  norm_num[Line53.total,Line53.offset] at p4


  constructor
  ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,band.cap,band.cc,mn,p2,gate.crossFour68]
  ·linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,ri,mn,band.cap,band.cc,p2]
  ·intro db0 dt0 du0 ix0
   have locpi1:=prices ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cLocalE32At32x65_1⟩⟩
   norm_num[Line53.total,Line53.offset] at locpi1
   rcases band.layer32 rfl with layer|layer|layer
   ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,mn,p3,p4,locpi1,layer,mv.core.plain53.r3]
   ·linarith only[b.hz,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p1,p2,layer]
   ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,band.cc,gate.short41b,gate.cross15,mv.core.plain53.r2,mn,dt0,layer,locpi1,coin237,coin240,coin185]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·have locpi1:=prices ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cLocalE32At32x65_1⟩⟩
   norm_num[Line53.total,Line53.offset] at locpi1
   rcases band.layer32 rfl with layer|layer|layer
   ·rcases band.band66 rfl with small|high|⟨mid,mix32⟩
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·right;left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p13,b.p15,b.p16,b.sn,b.hb,b.ixn,b.r0,band.cap,band.cc,fit65.den,u0,mn,p3,p4,jn,ln,gn,gm,failure,small,roof,gate.crossFour68]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      right;left;linarith only[b.n3,b.p9,b.p13,b.p16,b.p17,b.dn,b.r0,b.r1,band.cap,band.cc,fit65.den,u0,mn,p3,p4,jn,ln,lm,gm,failure,small,a0,a2,gate.crossFour68,mv.core.plain53.r0]
    ·left;linarith only[layer,high]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·right;right;linarith only[b.n0,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,b.ixn,b.r0,band.cc,crs3,mn,p3,p4,jn,lm,gn,gm,failure,locpi1,mid,mix32,roof,gate.crossFour68]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      right;right;linarith only[b.n0,b.p9,b.p16,b.p17,b.un,b.r0,b.r1,band.cc,crs3,mn,p3,p4,jn,lm,gn,gm,failure,locpi1,mid,mix32,a0,a2,gate.crossFour68,mv.core.plain53.r0,mv.core.plain53.r2]
   ·left;linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p1,p2,jn,ln,gm,failure,layer]
   ·left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.ht,b.r0,b.r6,band.cc,gate.cross15,mv.core.plain53.r2,mv.core.plain53.r3,mn,jn,ln,gn,gm,failure,layer,locpi1,coin237,p2]
  ·linarith only[b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,fit65.low,fit65.gap,fit65.range,fit65.spread,mn,band.cap,band.cc,p1,p3,p4,jn,ln,lm,gn,failure]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofE3263

section Batch68PriceProofP6463
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeP64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin261:=prices ⟨53356821,53356821,-47759234,11789958,27552381,-39342337,-11103921,0,2537098,0,1000000,6421537,-11769639,0,325166,809914,1402059⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p2 (by omega)⟩
  have coin262:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by omega)⟩
  norm_num[Line53.total,Line53.offset] at coin261 coin262
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q2:=prices ⟨53356821,53356821,-47759234,11789958,27552381,-39342337,-11103921,0,2537098,0,1000000,6421537,-11769639,0,325166,809914,1402059⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p2 hp⟩
  norm_num[Line53.total,Line53.offset] at q2
  have new0:=prices ⟨1821348635,1762610333,-1655559226,438615244,929273566,-520108643,-388549361,0,96334953,50,24886608,165561189,-416849892,75574461,12359761,24562174,48954062⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointP64_0_63 hp⟩
  norm_num[Line53.total,Line53.offset] at new0


  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,fit65.high,fit65.variation,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,fit65.high,fit65.variation,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.area,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.low,pp,band.cap,band.cc,band.xx,p1,p2,q2,new0,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,band.cap,band.cc,band.xx,fit65.low,gate.cross13,gate.cross15,band.mn,fee,pp,cut,new0,p2]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     have locpi0:=prices ⟨18197858,17631811,-16560565,4208066,9475540,5264852,-4210387,0,1308050,50,248947,1570304,-3971663,212862,73859,279253,473086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17575578,17575478,-27278303,4233488,9406263,-13639151,-4438593,0,1366065,18606572,248150,1570668,-3687090,0,25803,187104,503770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1


     rcases band.layer64 heq with layer|layer|layer
     ·left;linarith only[b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r6,u0,pp,mn,band.cap,band.cc,band.xx,jn,ln,gm,failure,fee,locpi0,locpi1,layer]
     ·left;linarith only[b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r6,band.cap,band.cc,band.xx,fit65.low,u0,fee,jn,ln,gm,failure,layer,coin262,coin261,hpp]
     ·have aff68_0:=prices ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP64x68paa323b16d4⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n3,b.p9,b.p11,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.r6,band.cc,band.xx,band.mn,u0,fee,pp,p1,jn,lm,gn,gm,failure,locpi0,locpi1,layer,aff68_0]
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have locpi0:=prices ⟨18672444,17473531,-16410827,4325788,9234599,-13559788,-3637656,0,814894,50,246707,2155140,-4324166,1057194,161487,243097,491496⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At128x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨18574273,17506272,-16441801,4249050,9336826,-13585276,-3914811,0,1093076,16760541,247170,1981016,-4156834,610238,119114,291223,467793⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·left;linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,p2,jn,ln,gm,failure,fee,hpp,locpi1,i0,i1,i3,i4]
     ·left;linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,band.xx,p2,jn,ln,gm,failure,fee,hpp,locpi1,i0,i1,i3]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.ht,b.r0,b.r4,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i0,i1]
     ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.ht,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i1,i2]
     ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,locpi1,i2]
     ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,fine,locpi0,i0]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨1804296850,1768336785,-1660918710,422333818,949996320,-1372323118,-378379284,0,15000000020,1975028977,24967287,165928115,-436857381,15000010000,14414262,33294267,46554255⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
     ·left;linarith only[b.n0,b.p9,b.p15,b.p16,b.p17,b.un,b.sn,b.hb,b.r0,b.r4,b.r6,u0,fit65.gap,fit65.range,p2,crs3,jn,ln,gm,failure,fee,hpp,locpi1,i0,i1,i2,i3,i4]
     ·left;linarith only[b.n0,b.p8,b.p10,b.p11,b.p15,b.p16,b.un,b.sn,b.ha,b.ixn,b.r6,u0,fit65.gap,fit65.range,band.xx,p2,crs3,jn,ln,gm,failure,fee,hpp,locpi1,i0,i1,i2,i3]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0,i0,i1]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0,i0,i2]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0,i0,i2]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0,i0,i2]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,fine256,locpi0,i0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)


     have aff68_0:=prices ⟨1731242079,1176648334,-1644847786,389837557,960025521,-1349847078,-337864643,0,88595797,5000,27477753,41094374,-465315356,3345678127,19233006,36643033,46410039⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP512x68p46387853e5⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.p16,b.sn,b.hb,b.ixn,b.r0,b.r6,band.cap,band.cc,band.xx,band.mn,u0,fee,jn,lm,gn,gm,failure,hpp,fine256,p1,aff68_0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     left;linarith only[b.n0,b.n1,b.p9,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.r6,u0,band.cap,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     left;linarith only[b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r6,u0,fit65.range,band.cc,band.xx,band.mn,p1,q2,jn,ln,lm,gm,failure,fee,hpp,fine2048,locpi0]
   ·rw[max_eq_right cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     have locpi0:=prices ⟨18197858,17631811,-16560565,4208066,9475540,5264852,-4210387,0,1308050,50,248947,1570304,-3971663,212862,73859,279253,473086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17575578,17575478,-27278303,4233488,9406263,-13639151,-4438593,0,1366065,18606572,248150,1570668,-3687090,0,25803,187104,503770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1


     rcases band.layer64 heq with layer|layer|layer
     ·left;linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,pp,mn,band.cap,band.cc,band.xx,jn,ln,gn,gm,failure,fee,cut,locpi0,locpi1,layer]
     ·left;linarith only[b.n3,b.p8,b.p9,b.p15,b.dn,b.sn,b.hb,b.ixn,b.r0,band.cap,band.cc,band.xx,fit65.volume,band.mn,u0,fee,pp,jn,ln,lm,gm,failure,cut,layer,coin262,coin261,hpp]
     ·have aff68_0:=prices ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP64x68paa323b16d4⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n3,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r4,band.cc,band.xx,band.mn,u0,fee,pp,p1,jn,lm,gn,gm,failure,cut,locpi0,locpi1,layer,aff68_0]
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have locpi0:=prices ⟨18672444,17473531,-16410827,4325788,9234599,-13559788,-3637656,0,814894,50,246707,2155140,-4324166,1057194,161487,243097,491496⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At128x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨18574273,17506272,-16441801,4249050,9336826,-13585276,-3914811,0,1093076,16760541,247170,1981016,-4156834,610238,119114,291223,467793⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·left;linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r0,u0,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i0,i1,i2,i3,i4]
     ·left;linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r0,u0,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i0,i1,i2,i3]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i0,i1]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i1,i2]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i0,i2]
     ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.r0,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,fine,locpi0,i0]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have aff68_0:=prices ⟨1734708982,1175492085,-1643753933,390097254,958865701,-514571812,-343501516,0,92622134,5000,27461387,40756444,-460282642,100,18872519,34686396,46789896⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP256x68p6ef663506e⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     right;left;linarith only[b.n0,b.n1,b.p8,b.p10,b.p15,b.sn,b.ha,b.ixn,b.r0,band.cc,band.xx,fit65.size,band.mn,crs3,u0,fee,p2,jn,lm,gn,gm,failure,cut,hpp,fine256,locpi0,aff68_0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)


     have aff68_0:=prices ⟨1731242079,1176648334,-1644847786,389837557,960025521,-1349847078,-337864643,0,88595797,5000,27477753,41094374,-465315356,3345678127,19233006,36643033,46410039⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashP512x68p46387853e5⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     left;linarith only[b.n0,b.n1,b.n3,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r4,band.cap,band.cc,band.xx,band.mn,u0,fee,jn,lm,gn,gm,failure,cut,hpp,fine256,p1,aff68_0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,fine256,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r0,u0,fit65.range,band.cc,band.xx,band.mn,p1,q2,jn,ln,gn,gm,failure,fee,cut,hpp,fine2048,locpi0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.gap,fit65.range,pp,band.cap,band.cc,band.xx,p2,q2,new0,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,band.cap,band.cc,band.xx,fit65.low,fit65.area,fit65.width,fit65.range,band.mn,fee,pp,jn,ln,lm,gn,failure,cut,new0,p2]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofP6463

section Batch68PriceProofA3263
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p2:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1991208300,1352062800,-1824021700,587310200,919761900,-1106455900,-51866600,0,517420400,2613526000,29600000,157659500,-878363050,248362800,64365900,0,41393300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y61⟩
  norm_num[Line53.total,Line53.offset] at p3
  have new0:=prices ⟨18063129,17676744,-16603074,5470941,8247645,-13717986,-417908,0,5252646,16248754,249583,2733663,-7827037,2521266,380993,0,420208⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA32_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA32_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,fit65.volume,mn,band.cc,p2,fee]
  ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.volume,mn,band.cc,p2,fee]
  ·intro db0 dt0 du0 ix0
   rcases band.layer32 rfl with layer|layer|layer
   ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.den,mn,band.cap,band.cc,p2,p3,fee,layer]
   ·linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,mn,band.cap,band.cc,band.xx,p2,new1,fee,layer]
   ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,mn,band.cc,band.xx,p2,p3,new0,new1,fee,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases band.layer32 rfl with layer|layer|layer
   ·left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.sn,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,fit65.den,mn,band.cap,band.cc,p2,p3,jn,lm,gn,gm,failure,fee,layer]
   ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.sn,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p2,new1,jn,lm,gn,gm,failure,fee,layer]
   ·left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p17,b.op1,b.un,b.sn,b.hb,b.r4,u0,fit65.variation,mn,band.cc,band.xx,p2,new0,new1,jn,ln,gm,failure,fee,layer]
  ·linarith only[b.n3,b.p9,b.p15,b.p16,b.op1,b.bn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,u0,fit65.range,mn,band.cap,band.cc,band.xx,p2,new1,jt,ln,lm,gn,failure,fee]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofA3263

section Batch68PriceProofE6463
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeE64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨37235456310,29995201001,-27622395265,13415769279,9582693234,-3194230371,-13096344322,1001,3194230372,0,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p1 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p2


  constructor
  ·linarith only[b.n0,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,band.cc,fit65.range,band.mn,pp,p1,gate.cross15,gate.crossFour68]
  ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.ixn,b.r6,b.r7,fit65.low,ri,mn]
  ·intro db0 dt0 du0 ix0
   have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have coin92:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
    have coin177:=prices ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,peakE64gapx66⟩⟩
    norm_num[Line53.total,Line53.offset] at coin92 coin177
    have fixed1:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed1



    have fixed0:=prices ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_0_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed0
    have locpi0:=prices ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cLocalE64At64x65_0⟩⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·rcases band.layer64 heq with cut68|cut68|cut68
     ·linarith only[b.n3,b.p8,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.mn,crs3,pp,p2,fixed1,roof,locpi0,cut68]
     ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,fit65.variation,band.mn,pp,roof,fixed0,cut68]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.dn,b.un,b.sn,b.hm,b.ixn,band.cc,gate.cross3,band.mn,pp,dt0,roof,cut68,fixed1,coin92,coin177,hpp]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     rcases band.layer64 heq with cut68|cut68|cut68
     ·linarith only[b.n3,b.p9,b.p11,b.p12,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,band.cap,band.cc,band.mn,crs3,pp,p2,fixed1,a0,a1,a2,locpi0,cut68]
     ·linarith only[b.hz,b.n0,b.n1,b.p9,b.p11,b.p12,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,band.cap,band.cc,fit65.variation,band.mn,pp,a0,a1,a2,fixed0,cut68]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,band.cc,gate.cross3,mv.core.plain53.r3,band.mn,pp,dt0,a2,cut68,fixed1,coin92,coin177,hpp]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have coin219:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128denx67⟩⟩
    have coin220:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
    norm_num[Line53.total,Line53.offset] at coin219 coin220
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.dn,b.un,b.sn,b.hm,b.ixn,b.r6,band.cap,band.cc,gate.crossFour68,band.mn,dt0,hpp,roof,p4,coin220,coin219,fresh0]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,band.cap,band.cc,gate.crossFour68,mv.core.plain53.r3,band.mn,dt0,hpp,p4,coin220,coin219,fresh0]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have coin183:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by omega)⟩⟩
    have coin273:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by omega)⟩⟩
    norm_num[Line53.total,Line53.offset] at coin183 coin273
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,gate.crossFour68,band.mn,ri,hpp,roof,p4,coin273,coin183,p2]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,gate.crossFour68,mv.core.plain53.r2,band.mn,ri,hpp,p4,coin273,coin183,p2]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have coin183:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by omega)⟩⟩
    have coin273:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by omega)⟩⟩
    norm_num[Line53.total,Line53.offset] at coin183 coin273
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,gate.crossFour68,band.mn,ri,hpp,roof,p4,coin273,coin183,p2]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,gate.crossFour68,mv.core.plain53.r2,band.mn,ri,hpp,p4,coin273,coin183,p2]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have coin90:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
    have coin221:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by omega)⟩⟩
    norm_num[Line53.total,Line53.offset] at coin90 coin221
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,band.cap,band.cc,gate.cross3,band.mn,dt0,hpp,fine256,roof,coin221,p4,coin90]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,band.cap,band.cc,gate.cross3,mv.core.plain53.r2,band.mn,dt0,hpp,fine256,coin221,p4,coin90]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    linarith only[b.hz,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,fit65.volume,ri,band.cc,band.mn,p2,hpp,fine2048,fresh1]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have coin198:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at coin198
    have fixed0:=prices ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_0_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed0
    have fixed1:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed1


    have locpi0:=prices ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cLocalE64At64x65_0⟩⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    rcases band.layer64 heq with layer|layer|layer
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0


      right;left;linarith only[b.n3,b.p9,b.p13,b.p15,b.p16,b.un,b.sn,b.hb,b.hm,b.ixn,b.r0,band.cap,band.cc,gate.cross15,gate.crossFour68,band.mn,pp,jn,ln,gn,gm,failure,layer,roof,coin198,aff68_0,locpi0,hpp]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0


      right;left;linarith only[b.n3,b.p16,b.p17,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cap,band.cc,gate.cross15,gate.crossFour68,mv.core.plain53.r2,band.mn,u0,pp,jn,ln,gm,failure,layer,a2,coin198,aff68_0,locpi0,hpp]
    ·left;linarith only[b.n0,b.p9,b.p13,b.p16,b.op1,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p2,jt,jo,lm,gn,gm,failure,fixed0,layer]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p13,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,fit65.gap,band.mn,crs3,pp,jn,lm,gn,failure,fixed1,layer,roof,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r1,band.cc,fit65.gap,band.mn,crs3,pp,jn,lm,gn,failure,fixed1,layer,a0,a1,a2,aff68_0]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p8,b.p13,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,crs3,p2,jn,ln,gn,gm,failure,i0,i1,i2,i3,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.r0,b.r1,crs3,p2,jn,ln,gn,gm,failure,i0,i1,i3,a0,gate.crossFour68,mv.core.plain53.r0,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p8,b.p13,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,crs3,p2,jn,ln,gn,gm,failure,i0,i1,i2,i3,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.r0,b.r1,crs3,p2,jn,ln,gn,gm,failure,i0,i1,i3,a0,gate.crossFour68,mv.core.plain53.r0,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p13,b.p15,b.p16,b.un,b.ixn,b.r0,b.r4,band.cc,band.mn,crs3,p2,jn,ln,gn,gm,failure,hpp,i0,i1,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p11,b.p13,b.p16,b.un,b.sn,b.ha,b.r0,b.r1,band.cc,band.mn,crs3,u0,p2,jn,ln,gm,failure,hpp,i0,i1,a0,gate.crossFour68,mv.core.plain53.r0,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.un,b.r0,b.r4,band.cc,band.mn,crs3,p2,jn,ln,gn,gm,failure,hpp,i1,i2,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p16,b.p17,b.un,b.r0,b.r1,band.cc,band.mn,crs3,p2,jn,ln,gn,gm,failure,hpp,i1,i2,a0,a1,a2,gate.crossFour68,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,band.cc,crs3,p2,jn,ln,gn,gm,failure,i0,i2,roof,gate.crossFour68,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.p9,b.p14,b.p16,b.p17,b.un,b.r0,b.r1,band.cc,crs3,p2,jn,ln,gn,gm,failure,i1,i2,a0,a1,a2,gate.crossFour68,mv.core.plain53.r2,aff68_0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p13,b.p15,b.p16,b.un,b.sn,b.hb,b.ixn,b.r0,fit65.low,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine,fresh0,i0,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.un,b.r1,fit65.low,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine,fresh0,i0,a0,a1,a2]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·right;right;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tn,b.un,b.r4,crs3,jn,lm,gn,gm,failure,fresh1,i0,i1,i2,i3,roof,gate.crossFour68]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      right;right;linarith only[b.n1,b.n3,b.p9,b.p11,b.p12,b.p13,b.p14,b.p16,b.tn,b.un,b.r0,b.r6,crs3,jn,lm,gn,gm,failure,fresh1,i0,i1,i3,a0,gate.crossFour68,mv.core.plain53.r3]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p13,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p13,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fresh1,i0,i2,a0,a1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,a0,a1,a2]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p13,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.hb,b.ixn,b.r0,band.cc,band.mn,p1,p2,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,b.r6,band.cc,band.mn,p1,p2,jn,ln,gn,gm,failure,hpp,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p8,b.p13,b.p14,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,b.r6,band.cc,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.sn,b.ha,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n3,b.p9,b.p13,b.p16,b.p17,b.op1,b.un,b.ixn,b.r0,band.cc,band.mn,p2,crs3,jn,ln,gn,gm,failure,hpp,fine256,fresh0,fresh1,i0,a0,a1,a2]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·left;linarith only[b.n1,b.n3,b.p9,b.p13,b.p16,b.op1,b.un,b.ixn,b.r0,b.r4,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i2,i3,roof]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      left;linarith only[b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.ixn,b.r6,p2,crs3,jn,ln,gn,gm,failure,fresh1,i0,i1,i3,a2]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p10,b.p13,b.p15,b.p16,b.un,b.sn,b.ha,b.hm,b.ixn,b.r0,band.cc,fit65.gap,band.mn,crs3,jn,ln,gn,gm,failure,hpp,fine256,i0,roof,aff68_0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.r0,b.r1,band.cc,fit65.gap,band.mn,crs3,jn,ln,gn,gm,failure,hpp,fine256,i0,a0,a1,a2,aff68_0]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    left;linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.un,b.r0,b.r6,b.r7,fit65.volume,band.cc,band.mn,p1,crs3,jn,ln,gn,gm,failure,hpp,fine2048,fresh1]
  ·linarith only[b.p13,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,b.r6,b.r7,fit65.low,fit65.range,fit65.volume,mn,band.cc,p2,jn,ln,lm,gn,failure]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofE6463
