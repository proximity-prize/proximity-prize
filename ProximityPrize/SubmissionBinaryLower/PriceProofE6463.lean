import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofE6463x98
import ProximityPrize.SubmissionBinaryLower.WideEven70
import ProximityPrize.SubmissionBinaryLower.EvenSpan70
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE128spread67
import ProximityPrize.SubmissionBinaryLower.BranchE256Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.FreshE12864
import ProximityPrize.SubmissionBinaryLower.LocalE64At64x65
import ProximityPrize.SubmissionBinaryLower.PointE6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x268p0r0:EvenRules53 64 ⟨20000003000,18650683194,-19999997000,8072458030,8290186445,-16362644074,-9687214806,698514281,3011785538,16362644194,209426907,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ezr,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,d0x0,d1x1,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d0x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 w (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ez,erz,d1x1,d1x2,d1x3,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x2,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ya,erz,d1x1,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,ez,erz,d1x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,ez,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,yn,hg,hw,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hg,ie,d0x0,d1x0,d1x2,d1x3,d1x5]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 r (42) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d1x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d3x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,yn,cm,lm,high.eq,high.w2,d0x0,d3x0,d4x0,d5x1]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x2,d4x3,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d3x0,d4x3,d5x0,d6x0,d7x0]
         ·linarith only[h.q.he.2,d2x0,d4x1,d7x0]
        ·linarith only[h.q.he.2,h.bi,d2x0,d4x1,d6x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d4x1]
    ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d2x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 w (77) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·rcases step53 i (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d2x0,d4x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,av,yn,hg,ie,high.eq,d3x0,d5x0,d6x0]
      ·rcases step53 k (38) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,ay,ie,high.eq,d1x0,d4x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,hg,d2x0,d3x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,d1x0,d4x0,d6x0,d6x1,d6x5]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·linarith only[d4x0,d5x0,d6x0]
        ·rcases step53 k (37) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ay,ie,high.eq,d1x0,d2x0,d3x0,d6x0,d7x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,um,ay,hg,ie,high.eq,d2x0,d4x0,d5x2]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d4x1,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (25) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x0,d4x1,d6x0]
        ·rcases step53 k (38) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,d1x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,hg,d2x0,d3x0,d5x0,d7x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,d2x0,d4x2]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x0,d4x1,d5x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x2,d4x3]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hi,high.eq,d0x0,d1x0,d3x0,d4x1,d4x2,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x2,d5x3]
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x3,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·linarith only[ya,lm,high.w5,d1x0,d2x0,d3x0,d4x1,d7x0,d8x0,d10x0]
            ·rcases step53 p (156) with d11x0|d11x0
             ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d3x0,d5x3,d7x0,d9x0,d10x0,d11x0]
             ·rcases step53 w (87) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ya,hg,high.eq,d0x0,d3x0,d5x3,d6x0,d8x0,d10x0,d12x0]
              ·linarith only[h.q.he.2,high.w5,d1x0,d7x0,d9x0,d12x0]
           ·rcases step53 r (46) with d10x0|d10x0
            ·linarith only[h.q.hi,d3x0,d4x1,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x0,d5x3,d6x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d7x0,d11x0,d12x0]
              ·rcases step53 k (54) with d13x0|d13x0
               ·linarith only[high.w5,d1x0,d2x0,d3x0,d4x1,d7x0,d12x0,d13x0]
               ·rcases splitGap53 h.q.hp (by decide) (25) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d5x3,d6x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d5x3,d6x0,d7x0,d14x0]
         ·linarith only[h.q.he.2,d3x0,d4x1,d7x0]
        ·linarith only[h.q.he.2,h.bi,d3x0,d4x1,d6x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d3x1,d3x5]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x233p0r15 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,erz,kz,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ay,erz,d0x0,d1x1,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,az,d0x0,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d1x1,d1x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hmin,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,yn,hmin,hg,d1x0,d2x0,d3x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uk,yn,hmin,hg,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,hg,d2x0,d2x2,d2x5,d3x0,d4x0]
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,hg,ie,d0x0,d1x0,d2x0,d2x5,d4x0]
   ·rcases step53 i (0) with d2x0|d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,hmin,hg,d0x0,d1x0,d2x0,d4x0,d4x5]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,uk,yn,hmin,hg,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d0x0,d2x0,d3x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hmin,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hrp (by decide) (-206) with d2x0|d2x0
    ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 htri (by decide) (411) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d3x0,d4x0]
      ·rcases splitMultiple53 hgap (by decide) (207) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (129) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,high.eq,d1x0,d4x0,d5x0,d6x0]
        ·rcases splitMultiple53 hgre (by decide) (-414) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (312) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,un,ut,yn,hg,ie,la,high.eq,d1x0,d6x0,d8x0]
          ·rcases splitMultiple53 hgap (by decide) (209) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d8x0,d9x0]
           ·rcases splitMultiple53 h.hd (by decide) (130) with d10x0|d10x0
            ·linarith only[h.q.he.2,d1x0,d8x0,d9x0,d10x0]
            ·rcases splitMultiple53 hgap (by decide) (210) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d10x0,d11x0]
             ·rcases splitMultiple53 hkpe (by decide) (315) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d11x0,d12x0]
              ·rcases splitMultiple53 hgap (by decide) (211) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d13x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d6x0,d7x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,ay,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,hmin,high.eq,high.w2,d1x0,d2x0,d3x2,d3x3]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,hmin,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2,d4x3]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,h.pay.floor,ut,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0]
        ·linarith only[h.q.he.2,d0x0,d3x1,d6x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d5x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,hmin,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d0x4,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0,d3x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ay,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x120p0r0:EvenRules53 64 ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d1x2,d2x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.pay.floor,un,uv,av,rb,hg,ie,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d0x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d2x0,d3x0,d3x3]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hw,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hw,d3x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 r (42) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d1x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d4x0]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.pay.floor,un,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d6x1]
       ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x1,d5x2,d5x3]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.pay.pole.1,un,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x1,d5x3]
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d5x1]
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d5x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d2x0,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·rcases step53 k (37) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d4x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d5x0,d6x0]
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d3x0,d4x0,d5x0,d6x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,d3x0,d5x0,d6x0]
        ·rcases step53 k (38) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,hg,ie,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,un,hg,d1x0,d3x0,d6x0,d7x0]
       ·rcases step53 k (38) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[ay,d5x1,d6x0]
        ·rcases step53 r (52) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d3x0,d4x0,d5x1,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (26) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d3x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d3x0,d8x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,d3x0,d5x2]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.floor,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d5x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hi,high.eq,d0x0,d1x0,d2x0,d4x1,d4x2,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x2,d5x3]
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 a (18) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (25) with d9x0|d9x0
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d5x3,d6x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x3,d11x0,d12x0]
             ·rcases step53 r (50) with d12x0|d12x0
              ·linarith only[ya,hg,high.eq,high.w5,d1x0,d4x1,d6x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d5x3,d10x0,d12x0]
            ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d3x0,d5x3,d6x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x3,d8x0,d9x0]
          ·rcases step53 w (93) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.pay.pole.1,un,ya,hg,high.eq,d1x0,d3x0,d5x3,d8x0,d9x0]
           ·linarith only[high.eq,high.w5,d1x0,d2x0,d4x1,d6x0,d7x0,d9x0]
         ·rcases step53 p (52) with d8x0|d8x0
          ·linarith only[h.pay.floor,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hi,d1x0,d4x1,d9x0]
           ·linarith only[h.q.hc,h.b0,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d1x0,d2x0,d3x0,d6x0,d7x0,d9x0]
        ·linarith only[h.q.he.2,d1x0,d4x1,d6x0]
      ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,d2x1]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases step53 w (76) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·linarith only[hg,hw,high.eq,d1x1,d1x3,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,high.eq,d1x0,d1x1,d4x0,d5x0]
      ·linarith only[high.eq,d1x1,d1x3,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d1x1,d2x0,d3x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,high.eq,high.w2,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,high.eq,high.w2,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,high.eq,high.w2,d1x0,d1x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE128new69:EvenRules53 128 ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,ezr,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,re,un,ut,uv,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (42) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d0x0,d1x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,hg,la,high.eq,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,lm,high.eq,high.w5,d1x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x4]
    ·rcases step53 k (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d3x0,d4x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x1,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·rcases step53 w (171) with d6x0|d6x0
        ·rcases step53 k (85) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x0,d2x2,d6x0,d7x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d2x2,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,d2x1,d3x0,d6x0,d8x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d3x0,d4x1,d4x2,d6x0,d7x0]
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d4x1,d5x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d1x0,d3x0,d4x1,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d1x0,d3x0,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d1x0,d3x0,d6x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x1,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x88y0r5:EvenRules53 256 ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.so,un,ut,ue,hg,hw,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 r (205) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.b0,un,ut,cm,hg,la,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (101) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d4x0]
      ·linarith only[h.q.hv.1,h.b0,h.so,un,ut,cm,hg,ie,d0x0,d3x0,d4x0]
    ·linarith only[h.q.he.1,d1x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
    ·linarith only[h.q.he.2,d1x0,d2x0]
    ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,cm,hg,d0x0,d1x0,d2x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 p (1665) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith only[d2x0,d7x0]
         ·linarith only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0,d7x1]
        ·rcases step53 k (213) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,lm,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,ya,ie,lm,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 k (213) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d7x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d2x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 p (1647) with d7x0|d7x0
         ·rcases step53 k (213) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d5x1,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d3x0,d5x1,d6x0,d7x0,d8x0]
         ·rcases step53 k (213) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d3x0,d4x0,d6x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
         ·rcases step53 w (343) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ya,hg,high.eq,d0x0,d3x0,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.bi,un,ie,high.w5,d0x0,d1x0,d3x0,d4x0,d7x0,d8x0]
         ·rcases step53 k (213) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,d0x0,d1x0,d3x0,d4x0,d8x0]
     ·linarith only[d2x0,d3x4]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x0,d2x1,d2x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d1x0,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d3x0,d4x1,d4x2]
      ·rcases step53 k (213) with d5x0|d5x0
       ·linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x1,d3x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (1666) with d5x0|d5x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d3x0,d4x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·rcases step53 w (343) with d6x0|d6x0
        ·linarith only[ya,hg,high.eq,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d3x0,d5x0,d6x0]
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d3x0,d6x0]
     ·linarith only[ie,high.w2,d2x1,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (1666) with d5x0|d5x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d3x0,d4x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·rcases step53 w (343) with d6x0|d6x0
        ·linarith only[ya,hg,high.eq,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d3x0,d5x0,d6x0]
       ·rcases step53 k (213) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d3x0,d6x0]
     ·linarith only[ie,high.w2,d2x1,d3x0,d3x1]
   ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE1024new69:EvenRules53 1024 ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,uv,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,cm,hg,la,high.eq,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,lm,high.eq,high.w5,d0x0,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200

private theorem evenJoint128x70 {P:ℤ} {z y j c x:ℚ} (b:Band53 P z y j c x) (h:P=128):
 3*j≤2*y:=by
 have pp:(P:ℚ)=128:=by exact_mod_cast h
 rcases b.p128 h with ⟨a,d,_⟩|⟨a,d,_⟩|⟨a,d⟩|⟨a,_,d⟩|⟨a,_,d,_⟩|a
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d,b.zn]
 ·linarith only[a,b.mn,b.fine (by omega),pp]

private theorem evenJoint256x70 {P:ℤ} {z y j c x:ℚ} (b:Band53 P z y j c x) (h:P=256):
 2*j+510≤y:=by
 have pp:(P:ℚ)=256:=by exact_mod_cast h
 rcases b.p256 h with ⟨a,d,_⟩|⟨a,d,_⟩|⟨a,d⟩|⟨a,_,d⟩|⟨a,_,d⟩|⟨a,_,d⟩|a
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,d]
 ·linarith only[a,b.mn,b.fine256 (by omega),pp]

theorem activeE64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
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
  have p3:=prices ⟨3187124529,2864833791,-3672172515,1070463536,1149485084,-440409474,-1300853990,52693436,381760859,0,29245924,66593449,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y61 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  constructor
  ·have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have co_SpanE64new69:=prices ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE64new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE64new69
    linarith only[b.tn,b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,fit65.volume,mv.core.plain53.r2,gate.crossFour68,band.cap,band.cc,mn,co_SpanE64new69]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have co_SpanE128new69:=prices ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE128new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE128new69
    have ct_payE128span:=prices ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE128span⟩⟩
    norm_num[Line53.total,Line53.offset] at ct_payE128span
    have qfine128:=band.fine (by omega)
    linarith only[b.tn,gate.cross15,ri,b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.cor,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,band.cc,hpp,ct_payE128span,band.mn,qfine128]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have co_SpanE256new69:=prices ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE256new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE256new69
    have ct_payE256span:=prices ⟨404912557786,316053522266,-304099218419,142854740992,106013254705,-35337750235,-142102867966,0,35337750235,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256span⟩⟩
    norm_num[Line53.total,Line53.offset] at ct_payE256span
    have extra71x0:=prices ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x88y0r5⟩⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    linarith only[b.tn,gate.cross15,ri,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,band.cap,band.cc,hpp,extra71x0,band.mn]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have co_SpanE512new69:=prices ⟨14225258,11112254,-10689023,5003962,3754514,-3606159,-4992514,0,1236553,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE512new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE512new69
    have ct_payE512span:=prices ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE512span⟩⟩
    norm_num[Line53.total,Line53.offset] at ct_payE512span
    linarith only[b.tn,gate.cross15,ri,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,band.cap,band.cc,hpp,ct_payE512span,band.mn]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have co_SpanE1024new69:=prices ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE1024new69⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE1024new69
    have qfine512:=band.fine512 (by omega)
    have extra71x0:=prices ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x98⟩⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    linarith only[b.tn,gate.crossFour68,fit65.high,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,band.cc,hpp,band.mn,qfine512,extra71x0]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have co_SpanE2048new69:=prices ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,SpanE2048new69 le_rfl⟩⟩
    norm_num[Line53.total,Line53.offset] at co_SpanE2048new69
    linarith only[b.tn,b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mv.core.plain53.r2,gate.cross15,gate.crossFour68,band.cap,band.cc,band.mn,hpp,co_SpanE2048new69]
  ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.ixn,b.r6,b.r7,fit65.low,ri,mn]
  ·intro db0 dt0 du0 ix0; left
   have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have fixed1:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed1
    have p4:=prices ⟨56186,56186,-61019,24901,25701,-9890,-29787,0,8972,0,1000,3708,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,rE64y62⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    have fixed0:=prices ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_0_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed0
    have locpi0:=prices ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cLocalE64At64x65_0⟩⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·rcases band.layer64 heq with cut68|cut68|cut68
     ·linarith only[b.n3,b.p8,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.mn,crs3,pp,p2,fixed1,roof,locpi0,cut68]
     ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,fit65.variation,band.mn,pp,roof,fixed0,cut68]
     ·have extra71x0:=prices ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x120p0r0⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨29360033351,21861400136,-24320391232,9081065351,10732944430,-19814009381,-11847722608,557389189,3881435836,30000000120,335497361,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x267y2r7⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨20000003000,18650683194,-19999997000,8072458030,8290186445,-16362644074,-9687214806,698514281,3011785538,16362644194,209426907,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x268p0r0⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      linarith only[gate.cross3,fit65.gap,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.un,b.ixn,b.r6,band.cc,mn,db0,dt0,roof,cut68,extra71x0,extra71x1,extra71x2]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     rcases band.layer64 heq with cut68|cut68|cut68
     ·linarith only[b.n3,b.p9,b.p11,b.p12,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,band.cap,band.cc,band.mn,crs3,pp,p2,fixed1,a0,a1,a2,locpi0,cut68]
     ·linarith only[b.hz,b.n0,b.n1,b.p9,b.p11,b.p12,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,band.cap,band.cc,fit65.variation,band.mn,pp,a0,a1,a2,fixed0,cut68]
     ·have extra71x0:=prices ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x120p0r0⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨29360033351,21861400136,-24320391232,9081065351,10732944430,-19814009381,-11847722608,557389189,3881435836,30000000120,335497361,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x267y2r7⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨20000003000,18650683194,-19999997000,8072458030,8290186445,-16362644074,-9687214806,698514281,3011785538,16362644194,209426907,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x268p0r0⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      linarith only[gate.cross3,fit65.gap,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.r6,b.r7,band.cc,du0,ix0,a2,cut68,extra71x0,extra71x1,extra71x2]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have hp2:128≤P:=by omega
    have fresh0:=prices ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_0_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh0
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have co_planE128spread1x66:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,planE128spread1x66⟩⟩
     norm_num[Line53.total,Line53.offset] at co_planE128spread1x66
     have co_priceE128denx67:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128denx67⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE128denx67
     have co_priceE128spreadx67:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE128spreadx67
     have ct_planE128rangex66:=prices ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,planE128rangex66⟩⟩
     norm_num[Line53.total,Line53.offset] at ct_planE128rangex66
     have ct_cashE128x68pef07a3e363:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
     norm_num[Line53.total,Line53.offset] at ct_cashE128x68pef07a3e363
     have new0:=evenJoint128x70 band heq
     have extra71x0:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra72a167x0:=prices ⟨11107612636,10344408945,-9941775957,3650254108,4465253909,-7624556054,-4818956657,54113583,1522405697,8753198393,139567346,72598392,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x167tr6⟩⟩
     norm_num[Line53.total,Line53.offset] at extra72a167x0
     linarith only[gate.cross3,gate.crossFour68,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.ixn,b.r6,band.cc,du0,hpp,fresh0,roof,co_priceE128denx67,new0,extra71x0,band.mn,extra72a167x0]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have co_planE128spread1x66:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,planE128spread1x66⟩⟩
     norm_num[Line53.total,Line53.offset] at co_planE128spread1x66
     have co_priceE128denx67:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128denx67⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE128denx67
     have co_priceE128spreadx67:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE128spreadx67
     have ct_planE128rangex66:=prices ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,planE128rangex66⟩⟩
     norm_num[Line53.total,Line53.offset] at ct_planE128rangex66
     have ct_cashE128x68pef07a3e363:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
     norm_num[Line53.total,Line53.offset] at ct_cashE128x68pef07a3e363
     have new0:=evenJoint128x70 band heq
     have extra71x0:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra72a183x0:=prices ⟨11107612636,10344408945,-9941775957,3650254108,4465253909,-7624556054,-4818956657,54113583,1522405697,8753198393,139567346,72598392,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x167tr6⟩⟩
     norm_num[Line53.total,Line53.offset] at extra72a183x0
     linarith only[gate.cross3,gate.crossFour68,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,band.cc,fresh0,a2,co_priceE128denx67,new0,extra71x0,extra72a183x0]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have co_fixed69x2500:=prices ⟨1600002000,2000,-1599999000,491971068,800220847,1600000000,-779460432,17373419,266738949,1600002000,29564160,7651637,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,fixed69x2500⟩⟩
     norm_num[Line53.total,Line53.offset] at co_fixed69x2500
     have co_planE256spread1x66:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_planE256spread1x66
     have co_siteE128x1x60:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_siteE128x1x60
     have new0:=evenJoint256x70 band heq
     have extra71x0:=prices ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x177y0r3⟩⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     linarith only[gate.crossFour68,crs3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.r6,band.cc,p2,du0,ix0,hpp,fine256,roof,co_fixed69x2500,new0,band.mn,extra71x0]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have co_fixed69x2500:=prices ⟨1600002000,2000,-1599999000,491971068,800220847,1600000000,-779460432,17373419,266738949,1600002000,29564160,7651637,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,fixed69x2500⟩⟩
     norm_num[Line53.total,Line53.offset] at co_fixed69x2500
     have co_planE256spread1x66:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_planE256spread1x66
     have co_siteE128x1x60:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_siteE128x1x60
     have new0:=evenJoint256x70 band heq
     have qfine256:=band.fine256 (by omega)
     have extra71x0:=prices ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x177y0r3⟩⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     linarith only[gate.cross3,gate.crossFour68,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r6,b.r7,band.cc,p2,db0,dt0,du0,ix0,a2,co_fixed69x2500,new0,qfine256,extra71x0]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have co_UnitE512new69:=prices ⟨200002000,195814980,-260045952,68935919,84598156,-33654444,-90825871,0,28127667,2000,2791547,2854896,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,UnitE512new69⟩⟩
     norm_num[Line53.total,Line53.offset] at co_UnitE512new69
     have extra72a227x0:=prices ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x227tr3⟩⟩
     norm_num[Line53.total,Line53.offset] at extra72a227x0
     have extra72a227x1:=prices ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x524tr3⟩⟩
     norm_num[Line53.total,Line53.offset] at extra72a227x1
     linarith only[gate.short41b,gate.cross15,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.tn,b.ixn,b.r6,band.cap,band.cc,p2,db0,du0,hpp,roof,co_UnitE512new69,band.mn,extra72a227x0,extra72a227x1]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have co_UnitE512new69:=prices ⟨200002000,195814980,-260045952,68935919,84598156,-33654444,-90825871,0,28127667,2000,2791547,2854896,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,UnitE512new69⟩⟩
     norm_num[Line53.total,Line53.offset] at co_UnitE512new69
     have extra72a232x0:=prices ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x227tr3⟩⟩
     norm_num[Line53.total,Line53.offset] at extra72a232x0
     have extra72a232x1:=prices ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x524tr3⟩⟩
     norm_num[Line53.total,Line53.offset] at extra72a232x1
     linarith only[gate.short41b,gate.cross15,b.p9,b.p11,b.p14,b.p16,b.p17,b.dn,b.tn,b.ixn,b.r6,b.r7,band.cap,band.cc,p2,du0,hpp,a2,co_UnitE512new69,band.mn,extra72a232x0,extra72a232x1]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have co_priceE256gapx67:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE256gapx67
     have co_cashE1024x68p5721477724:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
     norm_num[Line53.total,Line53.offset] at co_cashE1024x68p5721477724
     have qfine512:=band.fine512 (by omega)
     linarith only[gate.cross3,fit65.gap,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.un,b.ixn,b.r6,band.cc,db0,hpp,fresh1,roof,co_priceE256gapx67,co_cashE1024x68p5721477724,band.mn,qfine512]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have co_priceE256gapx67:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by omega)⟩⟩
     norm_num[Line53.total,Line53.offset] at co_priceE256gapx67
     have co_cashE1024x68p5721477724:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
     norm_num[Line53.total,Line53.offset] at co_cashE1024x68p5721477724
     have qfine512:=band.fine512 (by omega)
     linarith only[b.tn,gate.cross3,fit65.gap,b.n1,b.n3,b.p9,b.p11,b.p14,b.p16,b.p17,b.dn,b.r6,b.r7,band.cc,du0,ix0,hpp,fresh1,a2,co_priceE256gapx67,co_cashE1024x68p5721477724,band.mn,qfine512]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    have qfine2048:=band.fine2048 (by omega)
    have extra71x0:=prices ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x233p0r15 (by omega)⟩⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    linarith only[gate.cross15,fit65.range,fit65.spread,fit65.volume,b.p9,b.p11,b.p13,b.p14,b.p16,b.bn,b.dn,b.tn,b.r6,b.r7,band.cc,p2,du0,ix0,hpp,band.mn,qfine2048,extra71x0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have fixed0:=prices ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_0_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed0
    have fixed1:=prices ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,pointE64_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at fixed1
    have p4:=prices ⟨56186,56186,-61019,24901,25701,-9890,-29787,0,8972,0,1000,3708,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,rE64y62⟩⟩
    norm_num[Line53.total,Line53.offset] at p4
    have locpi0:=prices ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cLocalE64At64x65_0⟩⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    rcases band.layer64 heq with layer|layer|layer
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have aff68_1:=prices ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p7e9c8d0cf3⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_1
      have extra71x0:=prices ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x253p0r0⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0

      have extra72a289x0:=prices ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x289tr2⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a289x0
      right;right;right
      linarith only[b.tn,gate.cross3,u0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.ixn,b.r6,band.cap,band.cc,mn,jn,ln,gm,failure,locpi0,layer,roof,aff68_0,aff68_1,extra72a289x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have aff68_1:=prices ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p7e9c8d0cf3⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_1
      have extra71x0:=prices ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x253p0r0⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0

      have extra72a299x0:=prices ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x289tr2⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a299x0
      right;right;right
      linarith only[b.tn,gate.cross3,u0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,b.r7,band.cap,band.cc,jn,ln,gm,failure,locpi0,layer,a2,aff68_0,aff68_1,extra72a299x0]
    ·left;linarith only[b.n0,b.p9,b.p13,b.p16,b.op1,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p2,jt,jo,lm,gn,gm,failure,fixed0,layer]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      rcases band.envelope64 heq with new0|⟨new0,new1⟩|⟨new0,new1⟩|new0
      ·have extra72a305x0:=prices ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x289tr2⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a305x0
       right;right;right
       linarith only[b.tn,gate.cross3,fit65.den,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,mn,jn,gm,failure,fixed1,layer,roof,aff68_0,new0,extra72a305x0]
      ·have credit:=prices ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,betterE64x72⟩⟩
       norm_num[Line53.total,Line53.offset] at credit
       right;right;right
       linarith only[gate.cross15,u0,b.n1,b.p9,b.p13,b.p16,b.ht,b.ixn,b.r0,b.r4,b.r6,band.cc,mn,jn,ln,gn,gm,failure,fixed1,roof,aff68_0,new0,new1,credit]
      ·have credit:=prices ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,betterE64x72⟩⟩
       norm_num[Line53.total,Line53.offset] at credit
       right;right;right
       linarith only[gate.cross15,u0,b.n1,b.p9,b.p13,b.p16,b.ht,b.ixn,b.r0,b.r4,b.r6,band.cc,mn,jn,ln,gn,gm,failure,fixed1,roof,aff68_0,new0,new1,credit]
      ·have extra72a314x0:=prices ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x120p0r0⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a314x0
       have extra72a314x1:=prices ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x253p0r0⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a314x1
       have extra72a314x2:=prices ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pointE64_0_63⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a314x2
       left
       linarith only[b.tn,gate.crossFour68,b.p9,b.p11,b.p13,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hm,b.r3,band.cc,mn,jn,jo,ln,lm,gn,failure,layer,roof,new0,extra72a314x0,extra72a314x1,extra72a314x2]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE64x68p168e2824f5⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      rcases band.envelope64 heq with new0|⟨new0,new1⟩|⟨new0,new1⟩|new0

      ·have extra72a321x0:=prices ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x289tr2⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a321x0
       right;right;right
       linarith only[b.tn,fit65.den,crs3,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,mn,jn,gm,failure,fixed1,layer,a2,aff68_0,new0,extra72a321x0]
      ·have credit:=prices ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,betterE64x72⟩⟩
       norm_num[Line53.total,Line53.offset] at credit
       right;right;right
       linarith only[gate.cross15,u0,b.n1,b.p12,b.p13,b.p16,b.sn,b.ht,b.ha,b.ixn,b.r0,band.cc,mn,jn,ln,gn,gm,failure,fixed1,a0,a1,a2,aff68_0,new0,new1,credit]
      ·have credit:=prices ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,betterE64x72⟩⟩
       norm_num[Line53.total,Line53.offset] at credit
       right;right;right
       linarith only[gate.cross15,u0,b.n1,b.p12,b.p13,b.p16,b.sn,b.ht,b.ha,b.ixn,b.r0,band.cc,mn,jn,ln,gn,gm,failure,fixed1,a0,a1,a2,aff68_0,new0,new1,credit]
      ·have extra72a330x0:=prices ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x120p0r0⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a330x0
       have extra72a330x1:=prices ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x253p0r0⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a330x1
       left
       linarith only[b.tn,gate.crossFour68,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r6,band.cc,mn,jn,jo,ln,lm,gn,failure,fixed0,layer,a0,a2,new0,extra72a330x0,extra72a330x1]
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
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x300p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,gate.cross3,fit65.gap,u0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.r0,b.r6,mn,jn,ln,gm,failure,i0,i1,i3,roof,aff68_0,extra71x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x300p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,fit65.gap,crs3,u0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.r0,b.r6,b.r7,band.cc,jn,ln,gm,failure,i0,i1,i3,a2,aff68_0,extra71x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have new0:joint≤128:=(band.envelope128 heq).1 i0
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x300p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,gate.cross3,fit65.gap,u0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.r0,b.r6,jn,ln,gm,failure,i0,i2,i3,roof,aff68_0,new0,extra71x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have new0:joint≤128:=(band.envelope128 heq).1 i0
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x300p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,fit65.gap,crs3,u0,b.n1,b.n3,b.p9,b.p11,b.p14,b.p16,b.p17,b.dn,b.r0,b.r6,b.r7,jn,ln,gm,failure,i0,i3,a2,aff68_0,new0,extra71x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x300p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,gate.cross3,fit65.gap,u0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.r0,b.r6,band.cc,mn,jn,ln,gm,failure,i0,i1,roof,aff68_0,extra71x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x300p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,fit65.gap,crs3,u0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.r0,b.r6,b.r7,band.cc,mn,jn,ln,gm,failure,i0,i1,a2,aff68_0,extra71x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,gate.cross3,fit65.gap,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,jn,lm,gm,failure,hpp,i1,i2,roof,aff68_0,band.mn,extra71x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,fit65.gap,crs3,b.n0,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,jn,lm,gm,failure,hpp,i1,i2,a2,aff68_0,band.mn,extra71x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,fit65.gap,crs3,b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,jn,lm,gm,failure,i0,i2,roof,aff68_0,extra71x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      rcases (band.envelope128 heq).2.2 with low70|new0|new0
      ·linarith only[low70,i0]
      ·have extra71x0:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       right;right;right
       linarith only[b.tn,gate.cross3,fit65.gap,b.n0,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,jn,lm,gm,failure,i0,i2,a2,aff68_0,new0,extra71x0]
      ·linarith only[i1,new0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have ct_cashE128x68pef07a3e363:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_cashE128x68pef07a3e363
      rcases (band.envelope128 heq).2.2 with low70|new0|new0
      ·linarith only[low70,i0]
      ·have extra72a424x0:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a424x0
       right;right;right
       linarith only[b.tn,fit65.width,crs3,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,jn,lm,gm,failure,hpp,i0,roof,ct_cashE128x68pef07a3e363,new0,band.mn,extra72a424x0]
      ·left;linarith only[band.cc,crs3,jn,ln,gn,gm,failure,hpp,fine,fresh0,roof,band.mn,b.n0,b.n3,b.p10,b.p13,b.p15,b.p16,b.un,b.sn,b.ha,b.hm,b.ixn,b.r0,fit65.width,gate.crossFour68,new0,b.hz,jo]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_cashE128x68pef07a3e363:=prices ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE128x68pef07a3e363⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_cashE128x68pef07a3e363
      rcases (band.envelope128 heq).2.2 with low70|new0|new0
      ·linarith only[low70,i0]
      ·have extra72a432x0:=prices ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x328p0r1⟩⟩
       norm_num[Line53.total,Line53.offset] at extra72a432x0
       right;right;right
       linarith only[b.tn,gate.cross3,fit65.width,b.n0,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,jn,lm,gm,failure,hpp,i0,a2,ct_cashE128x68pef07a3e363,new0,band.mn,extra72a432x0]
      ·left;linarith only[band.cc,crs3,jn,ln,gn,gm,failure,hpp,fine,fresh0,a0,a1,a2,band.mn,b.n0,b.n3,b.p9,b.p11,b.p16,b.p17,b.un,b.r0,b.r1,fit65.width,gate.crossFour68,new0,b.hz,jo]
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
     ·have co_fixed69x2531:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at co_fixed69x2531
      right;right;left;linarith only[u0,ri,jn,lm,gn,gm,failure,i0,i1,i2,i3,roof,co_fixed69x2531,b.n1,b.n3,b.p8,b.p9,b.p11,b.p13,b.p16,b.tn,b.r4,b.r6,hpp,b.hz,jo]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have co_fixed69x2531:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at co_fixed69x2531
      right;right;left;linarith only[band.zn,u0,ri,jn,lm,gn,gm,failure,i0,i1,i3,a0,a2,co_fixed69x2531,b.n1,b.n3,b.p9,b.p11,b.p12,b.p13,b.p16,b.tn,b.sn,b.ha,b.r6,hpp,b.hz,jo]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a455x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a455x0
      have extra72a455x1:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a455x1
      right;right;right
      linarith only[b.tn,crs3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,p2,jn,ln,gm,failure,hpp,i0,i1,i2,i3,roof,extra72a455x0,extra72a455x1]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra71x0:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,gate.crossFour68,u0,b.n0,b.n1,b.p9,b.p11,b.p14,b.p16,b.p17,b.dn,b.ixn,b.r6,b.r7,p2,jn,ln,gm,failure,i0,i1,i3,a2,ct_payE256unit364,extra71x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a467x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a467x0
      have extra72a467x1:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a467x1
      right;right;right
      linarith only[b.tn,crs3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,p2,jn,ln,gm,failure,hpp,i0,i1,roof,band.mn,extra72a467x0,extra72a467x1]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a472x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a472x0
      have extra72a472x1:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a472x1
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,p2,jn,ln,gm,failure,hpp,i0,i1,a2,band.mn,extra72a472x0,extra72a472x1]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a476x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a476x0
      have extra72a476x1:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a476x1
      right;right;right
      linarith only[b.tn,crs3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,p2,jn,ln,gm,failure,hpp,i0,i2,roof,band.mn,extra72a476x0,extra72a476x1]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a481x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a481x0
      have extra72a481x1:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a481x1
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,p2,jn,ln,gm,failure,hpp,i0,i2,a2,band.mn,extra72a481x0,extra72a481x1]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a485x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a485x0
      have extra72a485x1:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a485x1
      right;right;right
      linarith only[b.tn,crs3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,p2,jn,ln,gm,failure,hpp,i0,i2,roof,band.mn,extra72a485x0,extra72a485x1]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a490x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a490x0
      have extra72a490x1:=prices ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x2531⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a490x1
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,p2,jn,ln,gm,failure,hpp,i0,i2,a0,a2,band.mn,extra72a490x0,extra72a490x1]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a494x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a494x0
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.r0,b.r6,band.cc,jn,lm,gm,failure,hpp,fresh1,i0,i2,roof,band.mn,extra72a494x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have extra72a499x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a499x0
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,jn,lm,gm,failure,hpp,fresh1,i0,i2,a0,a2,band.mn,extra72a499x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have qfine256:=band.fine256 (by omega)
      have extra72a503x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a503x0
      have extra72a503x1:=prices ⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x503tr2⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a503x1
      right;right;right
      linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,jn,lm,gn,failure,hpp,i0,roof,band.mn,qfine256,extra72a503x0,extra72a503x1]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_payE256unit364:=prices ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE256unit364⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE256unit364
      have qfine256:=band.fine256 (by omega)
      by_contra! nope71
      obtain ⟨no0,no1,no2,no3⟩:=nope71
      have qfine256:=band.fine256 (by omega)
      have extra72a511x0:=prices ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x494tr1⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a511x0
      have extra72a511x1:=prices ⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x503tr2⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a511x1
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.n3,b.p9,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,band.cc,jn,lm,gn,failure,hpp,i0,a2,qfine256,band.mn,extra72a511x0,extra72a511x1,no3]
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
     ·have ct_payE512unit406:=prices ⟨190863703859,2000,-259999999000,62054614701,119945395299,-182000000000,-111081689440,0,40163378880,260000002000,8150626783,5001218331,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE512unit406⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE512unit406
      have extra72a524x0:=prices ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x524tr3⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a524x0
      right;right;right
      linarith only[b.tn,fit65.den,fit65.gap,crs3,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,jn,ln,gm,failure,hpp,fresh1,i0,i1,i3,roof,band.mn,extra72a524x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_payE512unit406:=prices ⟨190863703859,2000,-259999999000,62054614701,119945395299,-182000000000,-111081689440,0,40163378880,260000002000,8150626783,5001218331,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE512unit406⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE512unit406
      have extra72a529x0:=prices ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x524tr3⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a529x0
      right;right;right
      linarith only[b.tn,gate.cross3,fit65.den,fit65.gap,b.n1,b.p9,b.p11,b.p14,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,b.r7,jn,ln,gm,failure,hpp,fresh1,i0,i1,i3,a2,extra72a529x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have extra71x0:=prices ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x443p0r11⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,p2,jn,ln,gm,failure,fresh1,i0,i1,i2,i3,roof,extra71x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x443p0r11⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.p9,b.p11,b.p14,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,p2,jn,ln,gm,failure,fresh1,i0,i1,i3,a2,extra71x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩

     ·have extra72a543x0:=prices ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x524tr3⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a543x0
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,jn,ln,gm,failure,hpp,fresh1,i0,i1,roof,band.mn,extra72a543x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1

      have extra72a547x0:=prices ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE6463x524tr3⟩⟩
      norm_num[Line53.total,Line53.offset] at extra72a547x0
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.ixn,b.r6,b.r7,band.cc,jn,ln,gm,failure,hpp,fresh1,i0,i1,a2,band.mn,extra72a547x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have qfine512:=band.fine512 (by omega)
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x443p0r11⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,crs3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,p2,jn,ln,gm,failure,fresh1,i0,i1,roof,qfine512,extra71x0]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have qfine512:=band.fine512 (by omega)
      have extra71x0:=prices ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x443p0r11⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,p2,jn,ln,gm,failure,fresh1,i0,i1,a2,qfine512,extra71x0]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have ct_payE512unit406:=prices ⟨190863703859,2000,-259999999000,62054614701,119945395299,-182000000000,-111081689440,0,40163378880,260000002000,8150626783,5001218331,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE512unit406⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE512unit406
      have qfine512:=band.fine512 (by omega)
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,jn,ln,gm,failure,hpp,fresh1,i0,roof,ct_payE512unit406,band.mn,qfine512]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have ct_payE512unit406:=prices ⟨190863703859,2000,-259999999000,62054614701,119945395299,-182000000000,-111081689440,0,40163378880,260000002000,8150626783,5001218331,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE512unit406⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE512unit406
      have qfine512:=band.fine512 (by omega)
      right;right;right
      linarith only[b.tn,gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,jn,ln,gm,failure,hpp,fresh1,i0,a2,ct_payE512unit406,band.mn,qfine512]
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
     ·have extra71x0:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨260000002000,260000002000,-91291241363,-36552151587,82197782768,-45645621181,-36552157587,0,27458693992,260000002000,12889681123,5630828976,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,payE1024unit433⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,jn,lm,gm,failure,hpp,fresh1,i0,i1,i3,roof,band.mn,extra71x0,extra71x1]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have extra71x0:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨260000002000,260000002000,-91291241363,-36552151587,82197782768,-45645621181,-36552157587,0,27458693992,260000002000,12889681123,5630828976,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_left rfl];exact ⟨rfl,rfl,payE1024unit433⟩⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n3,b.p9,b.p11,b.p14,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,jn,lm,gm,failure,fresh1,i0,i1,i3,a2,extra71x0,extra71x1]
    ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
     ·have aff68_0:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have ct_payE1024unit433:=prices ⟨260000002000,260000002000,-91291241363,-36552151587,82197782768,-45645621181,-36552157587,0,27458693992,260000002000,12889681123,5630828976,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE1024unit433⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE1024unit433
      have qfine512:=band.fine512 (by omega)
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,band.cc,jn,lm,gm,failure,hpp,i0,roof,aff68_0,ct_payE1024unit433,band.mn,qfine512]
     ·unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      have aff68_0:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have ct_payE1024unit433:=prices ⟨260000002000,260000002000,-91291241363,-36552151587,82197782768,-45645621181,-36552157587,0,27458693992,260000002000,12889681123,5630828976,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];rw[heq];exact ⟨rfl,rfl,payE1024unit433⟩⟩
      norm_num[Line53.total,Line53.offset] at ct_payE1024unit433
      have qfine512:=band.fine512 (by omega)
      right;right;right
      linarith only[b.tn,gate.cross3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.dn,b.un,b.r0,b.r6,b.r7,band.cc,jn,lm,gm,failure,hpp,i0,a2,aff68_0,ct_payE1024unit433,band.mn,qfine512]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have hp2:128≤P:=by omega
    have fresh1:=prices ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,freshE128_1_64 hp2⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh1
    right;right;left
    rcases mv.roof.fst with roof72|roof72
    ·linarith only[gate.cross3,gate.crossFour68,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.tn,b.un,b.ixn,b.r1,b.r6,band.cc,jn,lm,gn,gm,failure,hpp,fine2048,fresh1,band.mn,roof72]
    ·linarith only[gate.cross3,gate.crossFour68,b.n1,b.n3,b.p10,b.p11,b.p13,b.p14,b.p16,b.p17,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,band.cc,jn,lm,gn,gm,failure,hpp,fine2048,fresh1,band.mn,roof72]
  ·linarith only[b.p13,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,b.r6,b.r7,fit65.low,fit65.range,fit65.volume,mn,band.cc,p2,jn,ln,lm,gn,failure]
