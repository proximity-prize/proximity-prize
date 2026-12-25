import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalE64At64x65_0:EvenRules53 64 ⟨1947423700,1649501500,-1548511500,554389700,725473000,1669505200,-770690900,0,261579000,5000,23285600,172056500,5000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hK,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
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
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,un,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x2,d4x3,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·linarith only[h.q.he.2,h.q.ha,h.bi,h.pay.pole.1,un,cm,lm,high.eq,d0x0,d2x0,d3x0,d4x1,d4x3]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d4x1]
    ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d2x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,high.eq,d2x0,d3x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,high.eq,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,un,hg,d2x0,d3x0,d5x0]
      ·rcases step53 k (38) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,hg,ie,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ie,high.eq,d1x0,d2x0,d4x0,d5x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d4x1,d5x0]
       ·rcases step53 r (52) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d2x0,d3x0,d4x1,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d2x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d2x0,d7x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,d2x0,d4x2]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
       ·rcases splitGap53 h.modT (by decide) (5) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,ay,ie,lm,high.eq,d1x0,d3x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d1x0,d4x0,d5x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 p (47) with d6x0|d6x0
        ·rcases step53 a (6) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d1x0,d2x0,d3x1,d5x0,d6x0,d7x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d1x0,d2x0,d3x1,d6x0,d8x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d7x0]
         ·rcases step53 w (88) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,d1x0,d3x1,d5x0,d7x0,d8x0]
          ·rcases step53 T (20) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,d1x0,d2x0,d3x1,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d1x0,d7x0,d8x0,d9x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x3,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[ay,d5x1,d6x0]
        ·rcases step53 p (189) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x3,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x1,d4x0,d5x1,d7x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x2,d5x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x0,d3x3,d4x0,d4x1]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d3x0,d5x0]
       ·linarith only[h.q.hi,high.eq,d0x0,d1x0,d3x1,d3x2,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x2,d5x3]
       ·rcases step53 a (18) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (25) with d8x0|d8x0
          ·rcases step53 a (14) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (24) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·rcases step53 a (7) with d13x0|d13x0
               ·rcases step53 r (46) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (22) with d16x0|d16x0
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d17x0|d17x0
                   ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d12x0,d17x0]
                   ·rcases step53 k (53) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d18x0]
                    ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,hg,high.eq,high.w5,d3x1,d4x0,d5x3,d16x0,d17x0,d18x0]
                  ·linarith only[h.q.hi,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d12x0,d15x0,d16x0]
                 ·rcases step53 p (141) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x1,d4x0,d15x0,d17x0]
                   ·linarith only[h.q.hi,d3x1,d4x0,d14x0,d17x0]
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x1,d4x0,d15x0,d17x0]
                   ·linarith only[h.q.hi,d3x1,d4x0,d14x0,d17x0]
                ·linarith only[high.eq,d1x0,d2x0,d12x0,d13x0,d14x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d14x0|d14x0
                ·linarith only[ay,d13x0,d14x0]
                ·rcases step53 e (0) with d15x0|d15x0
                 ·linarith only[h.q.hi,d3x1,d4x0,d15x0]
                 ·rcases step53 b (0) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d5x3,d12x0,d15x0,d16x0]
                  ·linarith only[h.q.he.2,h.bi,d3x1,d4x0,d16x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,d1x0,d3x1,d4x0,d5x3,d11x0,d12x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d5x3,d10x0,d11x0]
            ·rcases step53 r (50) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x1,d4x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d4x0,d5x3,d8x0,d9x0,d11x0]
           ·rcases step53 k (54) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d2x0,d3x1,d4x0,d9x0,d10x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·rcases step53 p (74) with d13x0|d13x0
               ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d4x0,d5x3,d8x0,d10x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.pay.pole.1,un,hg,high.eq,high.w5,d2x0,d4x0,d8x0,d9x0,d11x0,d12x0,d13x0]
              ·linarith only[h.q.he.2,d3x1,d4x0,d12x0]
             ·linarith only[h.q.he.2,h.bi,d3x1,d4x0,d11x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x0,d5x3,d7x0,d8x0]
         ·rcases step53 w (93) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d2x0,d3x1,d4x0,d5x3,d7x0,d8x0]
          ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d3x1,d4x0,d6x0,d8x0]
        ·rcases step53 p (52) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hi,d3x1,d4x0,d8x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,d1x0,d2x0,d6x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.he.2,d3x1,d4x0,d10x0]
           ·linarith only[h.q.he.2,h.bi,d3x1,d4x0,d9x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hi,d3x1,d4x0,d8x0]
          ·rcases step53 k (55) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d4x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d1x0,d4x0,d6x0,d8x0,d9x0]
      ·linarith only[h.q.hi,high.eq,high.w2,d0x0,d1x0,d3x2,d4x0,d4x1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,lm,high.eq,high.w2,d1x1]
theorem cLocalE64At64x65_1:EvenRules53 64 ⟨2838148357,2043098740,-1977969696,792706860,816277054,-1608983809,-935500714,75014815,262017620,249762266,18181819,1500000020,0,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,erz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,d0x0,d1x1,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d0x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d0x0,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,erz,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,d1x0,d3x0]
     ·rcases step53 i (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·rcases step53 w (1) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pos,re,un,ut,yn,ie,d1x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,d4x0,d5x0,d6x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,hw,d2x0,d5x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,un,ut,yn,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,un,ut,yn,d1x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,d0x0,d5x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,d1x0,d1x2,d1x3,d1x5,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,d1x0,d1x2,d1x5,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,d0x0,d1x0,d1x5,d4x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,uv,yn,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ue,yn,rb,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,d0x0,d3x0,d3x3,d3x5,d4x0]
      ·linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,un,av,yn,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,yn,rb,ie,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hw,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,d3x0,d4x0,d5x0,d5x3,d5x5]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,hw,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hw,d5x0]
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
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·rcases step53 w (77) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d1x0,d2x0,d4x0]
      ·linarith only[h.q.he.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,la,high.eq,d0x0,d3x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d1x0,d2x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,hg,high.eq,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
      ·rcases step53 a (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x2,d3x3,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d5x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d5x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2,d4x3]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·linarith only[h.q.he.2,hg,lm,d0x0,d3x1,d4x1,d6x0]
        ·rcases step53 p (152) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x3,d6x0,d7x0,d8x0]
          ·rcases step53 r (45) with d9x0|d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d6x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,high.w5,d0x0,d2x0,d4x3,d5x0,d7x0,d8x0,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases step53 p (126) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d12x0|d12x0
              ·linarith only[ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x3,d10x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (23) with d13x0|d13x0
               ·rcases step53 p (119) with d14x0|d14x0
                ·rcases step53 i (0) with d15x0|d15x0
                 ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.he.2,d0x0,d3x1,d15x0]
                ·rcases step53 i (0) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d12x0,d13x0,d15x0]
                 ·linarith only[h.q.he.2,d0x0,d3x1,d15x0]
               ·rcases step53 p (100) with d14x0|d14x0
                ·rcases step53 a (11) with d15x0|d15x0
                 ·linarith only[high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x3,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d15x0]
                ·rcases step53 k (54) with d15x0|d15x0
                 ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d13x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d4x3,d5x0,d14x0,d15x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d10x0,d12x0]
              ·rcases step53 k (54) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,ut,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d4x3,d5x0,d11x0,d13x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d8x0]
          ·rcases step53 k (53) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d6x0,d9x0]
           ·rcases step53 a (4) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hi,d0x0,d3x1,d11x0]
             ·rcases step53 p (159) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,d0x0,d2x0,d4x3,d5x0,d6x0,d8x0,d9x0,d10x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,d0x0,d2x0,d5x0,d6x0,d8x0,d9x0,d10x0,d11x0,d12x0]
            ·rcases step53 r (45) with d11x0|d11x0
             ·linarith only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (22) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d7x0,d12x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d5x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 w (256) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
     ·rcases step53 k (128) with d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,av,ay,lm,high.eq,d2x0,d2x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,d2x0,d2x1,d3x0,d5x1,d5x2]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,d2x0,d2x1,d3x0,d5x1,d6x2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d5x1,d7x0]
         ·rcases step53 i (0) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.b0,h.so,d3x0,d4x0,d8x0]
          ·linarith only[h.q.he.2,d0x0,d6x1,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d5x1,d7x0]
         ·rcases step53 w (257) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d2x0,d4x0,d5x1,d6x1,d8x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,ut,ay,lm,high.eq,d2x0,d2x1,d4x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d5x1,d7x0]
         ·rcases step53 w (257) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d2x0,d4x0,d5x1,d6x1,d8x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,ut,ay,lm,high.eq,d2x0,d2x1,d4x0,d8x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ay,ie,lm,high.eq,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d2x1,d6x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 r (52) with d2x0|d2x0
    ·linarith only[hg,high.eq,d0x1,d0x3,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,d0x0,d0x1,d0x5,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d0x4,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0,d3x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,high.eq,d0x0,d0x1,d0x5,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
