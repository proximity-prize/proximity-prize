import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x300p0r1:EvenRules53 128 ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,av,ay,ezr,d0x0,d1x0,d2x0]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,yn,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,ezr,d0x0,d2x0,d3x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,yn,d0x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,erz,d0x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,d0x0,d1x1,d3x0,d3x1,d3x5,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d1x2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,ut,ay,rb,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,ur,yn,hg,ie,hw]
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
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·linarith only[d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.floor,un,yn,cm,ie,high.eq,high.w2,d0x0,d1x0,d3x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,ut,yn,cm,ie,high.eq,high.w2,d0x0,d1x0,d2x3]
    ·linarith only[h.q.he.2,h.q.ha,hg,lm,high.eq,high.w2,d0x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·linarith only[d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 r (102) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,un,yn,hg,ie,la,high.eq,d4x0,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ay,high.eq,d1x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 w (154) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,ie,high.eq,d1x0,d4x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ay,ie,high.eq,d1x0,d4x0,d5x0,d8x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,high.w5,d1x0,d5x0,d6x1]
     ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
      ·rcases step53 k (85) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d3x2,d4x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d2x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,hg,high.eq,d3x2,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ay,ie,lm,high.eq,d1x0,d3x0,d3x2,d4x0,d6x1,d7x0]
      ·rcases step53 k (86) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 k (85) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·rcases step53 k (77) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,um,ay,hg,ie,high.eq,d2x0,d3x2,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,uv,ay,high.eq,d1x0,d2x1,d3x0,d3x2,d8x0,d9x0]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d7x0,d8x0]
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·linarith only[d2x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d3x0,d6x0,d7x0,d8x1,d9x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d5x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,uv,ay,high.eq,d1x0,d3x0,d6x0,d7x0,d8x1,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d5x0,d10x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (52) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,hg,ie,high.eq,d2x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ay,ie,high.eq,d1x0,d2x1,d7x0,d8x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d5x0,d7x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d2x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.floor,uv,ay,high.eq,d1x0,d3x0,d5x0,d6x1,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ay,ie,high.eq,high.w5,d1x0,d3x0,d4x0,d6x1,d7x0]
    ·rcases step53 k (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 r (102) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,un,ut,yn,hg,ie,la,high.eq,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,yn,high.eq,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,yn,ie,high.eq,d1x0,d2x0,d6x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d3x0,d4x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,av,yn,ie,high.eq,d1x0,d3x0,d4x0]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d6x1]
       ·rcases step53 p (399) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x3,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,d0x0,d1x0,d4x0,d5x1,d6x0]
       ·linarith only[h.q.hi,high.eq,high.w2,d0x0,d1x0,d2x0,d5x1,d5x2]
       ·linarith only[h.q.he.1,high.eq,d0x0,d1x0,d2x0,d5x1]
       ·linarith only[h.q.he.1,high.eq,d0x0,d1x0,d2x0,d5x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[ay,d2x1,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 w (154) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,d2x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,d2x1,d3x0,d5x0,d6x0]
       ·rcases step53 k (77) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,hg,ie,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,d1x0,d4x0,d5x0,d6x0]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,d1x0,d2x1,d2x3,d3x0,d4x0,d5x1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,ie,high.eq,d1x0,d2x2,d2x3,d3x0,d4x0,d5x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,high.eq,d1x0,d2x1,d2x2,d3x0,d4x0,d5x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,high.eq,d1x0,d2x1,d2x2,d3x0,d4x0,d5x3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[ay,d2x1,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,ie,high.eq,d2x2,d4x0]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,d1x0,d2x1,d2x3,d3x0,d4x0,d5x1,d5x2]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with d7x0|d7x0
         ·rcases step53 r (104) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (51) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (31) with d11x0|d11x0
             ·rcases step53 r (102) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d15x0|d15x0
                 ·rcases step53 k (109) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (48) with d17x0|d17x0
                   ·rcases step53 a (20) with d18x0|d18x0
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with d19x0|d19x0
                     ·rcases splitGap53 h.q.hp (by decide) (47) with d20x0|d20x0
                      ·rcases step53 k (108) with d21x0|d21x0
                       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x3,d4x0,d5x1,d6x0,d10x0,d21x0]
                       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x3,d5x1,d6x0,d10x0,d20x0,d21x0]
                      ·linarith only[h.q.hi,ay,high.eq,d1x0,d4x0,d5x1,d6x0,d16x0,d19x0,d20x0]
                     ·rcases step53 r (96) with d20x0|d20x0
                      ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d5x1,d6x0,d19x0,d20x0]
                      ·linarith only[high.eq,d1x0,d4x0,d16x0,d18x0,d20x0]
                    ·rcases step53 k (108) with d19x0|d19x0
                     ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d4x0,d5x1,d6x0,d18x0,d19x0]
                     ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,hg,high.eq,high.w5,d2x3,d5x1,d6x0,d10x0,d17x0,d18x0,d19x0]
                   ·rcases step53 p (208) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·linarith only[high.eq,high.w5,d1x0,d2x3,d4x0,d5x1,d6x0,d16x0,d18x0,d19x0]
                     ·linarith only[h.q.he.2,d5x1,d6x0,d19x0]
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·linarith only[high.w5,d1x0,d4x0,d5x1,d6x0,d16x0,d17x0,d19x0]
                     ·linarith only[h.q.he.2,d5x1,d6x0,d19x0]
                  ·rcases step53 e (0) with d17x0|d17x0
                   ·linarith only[h.q.hi,d5x1,d6x0,d17x0]
                   ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x3,d6x0,d10x0,d15x0,d16x0,d17x0]
                 ·rcases step53 k (109) with d16x0|d16x0
                  ·linarith only[h.q.he.2,ya,high.eq,high.w5,d1x0,d4x0,d5x1,d6x0,d15x0,d16x0]
                  ·rcases step53 r (100) with d17x0|d17x0
                   ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d5x1,d6x0,d15x0,d17x0]
                   ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,high.w5,d1x0,d2x3,d6x0,d10x0,d14x0,d15x0,d16x0,d17x0]
                ·linarith only[h.q.hi,d5x1,d6x0,d12x0,d14x0]
               ·rcases step53 p (181) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (50) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d5x1,d6x0,d13x0,d15x0]
                 ·linarith only[h.q.hi,d5x1,d6x0,d12x0,d15x0]
                ·rcases splitGap53 h.q.hp (by decide) (50) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d5x1,d6x0,d13x0,d15x0]
                 ·linarith only[h.q.hi,d5x1,d6x0,d12x0,d15x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x3,d4x0,d6x0,d9x0,d10x0,d11x0,d12x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with d12x0|d12x0
              ·linarith only[ay,d11x0,d12x0]
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith only[h.q.he.2,hg,high.eq,high.w5,d9x0,d11x0,d13x0]
               ·linarith only[h.q.he.2,d5x1,d6x0,d13x0]
            ·linarith only[h.q.he.2,h.bi,d5x1,d6x0,d10x0]
           ·linarith only[h.q.hi,d5x1,d6x0,d8x0,d9x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hi,d5x1,d6x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x3,d4x0,d5x1,d6x0,d7x0,d8x0,d9x0]
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 k (110) with d9x0|d9x0
           ·linarith only[h.q.he.2,ya,high.eq,high.w5,d1x0,d4x0,d5x1,d6x0,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (52) with d10x0|d10x0
            ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d5x1,d6x0,d7x0,d10x0]
            ·rcases step53 a (38) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (18) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x3,d4x0,d5x1,d6x0,d8x0,d10x0,d12x0]
              ·rcases step53 k (111) with d13x0|d13x0
               ·linarith only[h.q.hi,high.eq,d1x0,d4x0,d5x1,d6x0,d10x0,d11x0,d13x0]
               ·rcases step53 e (0) with d14x0|d14x0
                ·linarith only[h.q.hi,d5x1,d6x0,d14x0]
                ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,ut,high.eq,d1x0,d6x0,d8x0,d10x0,d11x0,d12x0,d13x0,d14x0]
             ·rcases step53 p (141) with d12x0|d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,d5x1,d6x0,d13x0]
               ·rcases step53 w (188) with d14x0|d14x0
                ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,hg,d6x0,d8x0,d9x0,d10x0,d11x0,d12x0,d13x0,d14x0]
                ·rcases step53 i (0) with d15x0|d15x0
                 ·linarith only[h.pay.floor,high.eq,high.w5,d1x0,d4x0,d12x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.he.2,d5x1,d6x0,d15x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,d5x1,d6x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.w5,d1x0,d4x0,d6x0,d8x0,d10x0,d11x0,d12x0,d13x0]
          ·linarith only[h.q.he.2,h.bi,d5x1,d6x0,d8x0]
        ·linarith only[d2x1,d6x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d4x0,d5x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d4x0,d5x3]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,lm,high.eq,high.w2,d1x1]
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
theorem pay72PriceProofE6463x167tr6:EvenRules53 128 ⟨11107612636,10344408945,-9941775957,3650254108,4465253909,-7624556054,-4818956657,54113583,1522405697,8753198393,139567346,72598392,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,d0x0,d1x0,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,d0x0]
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
  ·rcases step53 r (102) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d2x0]
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,d0x0,d1x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,hg,high.eq,d0x0,d2x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·linarith only[d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (42) with d7x0|d7x0
         ·rcases step53 p (146) with d8x0|d8x0
          ·linarith only[h.q.he.1,h.q.hv.1,un,ie,lm,high.eq,d0x0,d1x0,d3x1,d6x0,d7x0,d8x0]
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x1,d5x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d3x1,d4x0,d6x0,d7x0,d9x0]
         ·rcases step53 k (106) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x1,d4x0,d5x0,d8x0]
          ·rcases step53 T (173) with d9x0|d9x0
           ·rcases step53 w (171) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d1x0,d3x1,d4x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,lm,high.eq,high.w5,d1x0,d3x1,d4x0,d6x0,d8x0,d9x0,d10x0]
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,av,ay,lm,high.eq,d1x0,d3x1,d4x0,d6x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,lm,high.eq,d1x0,d4x0,d6x0,d8x0,d10x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d3x1,d4x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (45) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d5x0,d6x0,d7x0]
        ·rcases step53 T (168) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (44) with d9x0|d9x0
           ·rcases step53 w (173) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d3x1,d4x0,d7x0,d8x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d3x1,d4x0,d7x0,d9x0]
         ·rcases splitGap53 h.modT (by decide) (42) with d8x0|d8x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·linarith only[d7x0,d8x0,d9x0]
           ·rcases step53 k (106) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,d1x0,d3x1,d4x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,d0x0,d1x0,d3x1,d4x0,d8x0,d9x0,d11x0]
          ·rcases step53 p (132) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d3x1,d5x0,d6x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith only[ay,d10x0,d11x0]
             ·rcases step53 r (88) with d12x0|d12x0
              ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d10x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d3x1,d4x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d8x0,d9x0,d13x0]
           ·rcases step53 k (106) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·rcases step53 p (134) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d3x1,d5x0,d6x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·linarith only[ay,d12x0,d13x0]
               ·rcases step53 w (173) with d14x0|d14x0
                ·linarith only[h.q.hc,h.bi,h.pay.floor,un,hg,ie,high.eq,d0x0,d3x1,d4x0,d11x0,d12x0,d13x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (44) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,d1x0,d3x1,d4x0,d9x0,d10x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d8x0,d15x0]
             ·rcases step53 w (173) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d4x0,d5x0,d6x0,d8x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d3x1,d4x0,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d4x0,d8x0,d11x0,d13x0]
      ·linarith only[d2x0,d4x4]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d0x0,d1x0,d2x1,d2x2,d2x3]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x1,d4x2,d4x3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with d5x0|d5x0
       ·rcases step53 r (104) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 a (31) with d10x0|d10x0
            ·rcases step53 r (102) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (50) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d14x0|d14x0
                ·rcases step53 k (109) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (48) with d16x0|d16x0
                  ·rcases step53 a (20) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (47) with d19x0|d19x0
                     ·rcases step53 k (108) with d20x0|d20x0
                      ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d8x0,d9x0,d20x0]
                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d8x0,d19x0,d20x0]
                     ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d15x0,d18x0,d19x0]
                    ·rcases step53 r (96) with d19x0|d19x0
                     ·linarith only[ya,hg,high.eq,high.w5,d2x1,d3x0,d9x0,d18x0,d19x0]
                     ·linarith only[high.eq,d0x0,d1x0,d15x0,d17x0,d19x0]
                   ·rcases step53 p (244) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d3x0,d4x3,d9x0,d16x0,d18x0]
                    ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d3x0,d8x0,d9x0,d16x0,d17x0,d18x0]
                  ·linarith only[high.w5,d0x0,d1x0,d2x1,d3x0,d9x0,d15x0,d16x0]
                 ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d8x0,d14x0,d15x0]
                ·rcases step53 k (109) with d15x0|d15x0
                 ·linarith only[ya,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d9x0,d14x0,d15x0]
                 ·rcases step53 p (196) with d16x0|d16x0
                  ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d3x0,d4x3,d9x0,d13x0,d15x0,d16x0]
                  ·rcases step53 w (183) with d17x0|d17x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,d3x0,d4x3,d8x0,d14x0,d15x0,d17x0]
                   ·linarith only[h.q.he.2,high.w5,d1x0,d9x0,d13x0,d17x0]
               ·linarith only[h.q.hi,d2x1,d3x0,d11x0,d13x0]
              ·rcases step53 p (181) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d9x0,d12x0,d14x0]
                ·linarith only[h.q.hi,d2x1,d3x0,d11x0,d14x0]
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d9x0,d12x0,d14x0]
                ·linarith only[h.q.hi,d2x1,d3x0,d11x0,d14x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d3x0,d4x3,d8x0,d10x0,d11x0]
            ·linarith only[h.q.he.2,hg,high.eq,high.w5,d7x0,d9x0,d10x0]
           ·linarith only[h.q.he.2,d2x1,d3x0,d9x0]
          ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d8x0]
         ·linarith only[h.q.hi,d2x1,d3x0,d6x0,d7x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d3x0,d4x3,d5x0,d6x0]
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 p (132) with d7x0|d7x0
         ·rcases step53 k (110) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d5x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (52) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d7x0,d8x0,d9x0]
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.he.2,d2x1,d3x0,d10x0]
         ·rcases step53 k (110) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d5x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (52) with d9x0|d9x0
           ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d5x0,d9x0]
           ·rcases step53 a (38) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d6x0,d9x0,d10x0]
            ·rcases step53 p (141) with d11x0|d11x0
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,d2x1,d3x0,d12x0]
              ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d1x0,d3x0,d6x0,d8x0,d9x0,d11x0,d12x0]
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,d2x1,d3x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.w5,d1x0,d3x0,d6x0,d8x0,d9x0,d10x0,d11x0,d12x0]
        ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d6x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,d1x1]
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
theorem pay72PriceProofE6463x289tr2:EvenRules53 64 ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.pay.pos,ezr,d0x0,d1x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d2x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,ut,ezr,erz,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,kz,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,kz,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,kz,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d1x1,d1x2,d1x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d1x1,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,hg,ie,hw]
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
  ·rcases splitGap53 h.q.hp (by decide) (25) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,ie,la,high.eq,d0x0,d1x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·linarith only[d2x0,d3x0,d4x0]
      ·rcases step53 k (38) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,cm,hg,ie,d1x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pos,un,cm,hg,ie,d0x0,d1x0,d4x0,d5x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,um,cm,hg,ie,high.eq,d0x0,d2x0,d3x2]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 k (38) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,hg,ie,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,hg,ie,d0x0,d1x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,ie,hw,high.eq,d0x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[ay,d2x1,d3x0]
     ·rcases step53 r (52) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,d0x0,d4x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,cm,hg,ie,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·linarith only[d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x1,d4x0,d5x0]
       ·rcases splitGap53 h.modT (by decide) (22) with d6x0|d6x0
        ·rcases step53 p (58) with d7x0|d7x0
         ·linarith only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 T (87) with d8x0|d8x0
          ·rcases step53 p (62) with d9x0|d9x0
           ·linarith only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,d1x0,d3x1,d4x0,d5x0,d8x0,d9x0]
           ·rcases splitGap53 h.modT (by decide) (21) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,d1x0,d3x1,d4x0,d5x0,d10x0]
            ·linarith only[un,d8x0,d10x0]
          ·rcases step53 w (86) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,lm,high.eq,d1x0,d3x1,d5x0,d6x0,d9x0]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,d1x0,d3x1,d4x0,d5x0,d6x0,d9x0]
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,lm,high.eq,d1x0,d5x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d4x0,d7x0,d8x0]
         ·rcases step53 a (2) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,un,hg,ie,high.eq,high.w2,d3x1,d5x0,d7x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d9x0,d10x0]
           ·rcases step53 w (86) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ya,hg,ie,high.eq,d5x0,d6x0,d9x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x0,d8x0,d10x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,hg,ie,lm,high.eq,d3x1,d5x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d4x0,d9x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,ie,lm,high.w5,d0x0,d1x0,d3x1,d4x0,d5x0]
       ·rcases step53 p (47) with d6x0|d6x0
        ·rcases step53 a (6) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d3x1,d5x0,d6x0,d7x0]
         ·rcases step53 T (83) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,d0x0,d1x0,d3x1,d6x0,d7x0,d8x0]
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·rcases step53 k (53) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d10x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d1x0,d3x1,d6x0,d8x0,d10x0]
           ·rcases step53 k (53) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d10x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,d0x0,d1x0,d3x1,d6x0,d9x0,d10x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d7x0]
         ·rcases splitGap53 h.modT (by decide) (21) with d8x0|d8x0
          ·rcases step53 p (48) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·linarith only[h.q.he.1,h.pay.floor,un,ay,high.eq,high.w5,d1x0,d3x1,d7x0,d8x0,d9x0,d10x0]
            ·rcases step53 T (83) with d11x0|d11x0
             ·linarith only[h.q.he.1,h.q.hv.1,un,ie,high.eq,high.w5,d0x0,d1x0,d3x1,d7x0,d9x0,d11x0]
             ·rcases h.uCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4⟩
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ya,ie,high.eq,high.w5,d1x0,d6x0,d7x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,high.w5,d1x0,d3x1,d6x0,d7x0,d8x0,d12x0]
           ·rcases step53 r (47) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (23) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,d1x0,d3x1,d7x0,d8x0,d11x0]
             ·linarith only[h.q.he.1,d10x0,d11x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d8x0,d10x0,d11x0]
             ·rcases step53 T (83) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,d0x0,d1x0,d3x1,d7x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ya,ie,high.w5,d1x0,d3x1,d7x0,d9x0,d10x0,d11x0,d12x0]
          ·rcases step53 w (88) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,d1x0,d5x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d1x0,d7x0,d8x0,d9x0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
     ·rcases step53 r (42) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.eq,d0x0,d1x0,d2x1,d2x2,d2x3,d3x0,d4x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,d0x0,d1x0,d2x3,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d4x1,d5x0]
       ·rcases step53 p (189) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ya,ie,high.eq,d0x0,d1x0,d2x1,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,d0x0,d1x0,d2x1,d2x2,d3x0,d4x3]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,d0x0,d1x0,d2x1,d3x0,d4x1,d4x2,d4x3]
      ·rcases step53 a (18) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (25) with d7x0|d7x0
         ·rcases step53 a (14) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (24) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·rcases step53 a (7) with d14x0|d14x0
                ·rcases step53 r (46) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d12x0,d15x0]
                 ·linarith only[high.eq,d0x0,d1x0,d11x0,d14x0,d15x0]
                ·linarith only[high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d11x0,d13x0,d14x0]
               ·linarith only[h.q.he.2,d2x1,d3x0,d13x0]
              ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d12x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d9x0,d10x0]
           ·rcases step53 r (50) with d10x0|d10x0
            ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,d0x0,d1x0,d3x0,d4x3,d7x0,d8x0,d10x0]
          ·rcases step53 k (54) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d8x0,d9x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·rcases step53 p (74) with d12x0|d12x0
              ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d3x0,d4x3,d7x0,d9x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.pay.pole.1,ut,hg,high.eq,high.w5,d0x0,d3x0,d7x0,d8x0,d10x0,d11x0,d12x0]
             ·linarith only[h.q.he.2,d2x1,d3x0,d11x0]
            ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d10x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d6x0,d7x0]
        ·rcases step53 w (93) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,d0x0,d2x1,d3x0,d4x3,d6x0,d7x0]
         ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d2x1,d3x0,d5x0,d7x0]
       ·rcases step53 p (52) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d2x1,d3x0,d7x0]
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·linarith only[h.pay.floor,high.eq,high.w5,d0x0,d1x0,d5x0,d6x0,d7x0,d9x0]
           ·linarith only[h.q.he.2,d2x1,d3x0,d9x0]
          ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d8x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d2x1,d3x0,d7x0]
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 p (54) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,d0x0,d1x0,d5x0,d7x0,d9x0,d10x0]
            ·rcases step53 k (55) with d11x0|d11x0
             ·linarith only[high.eq,high.w5,d0x0,d1x0,d5x0,d7x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,high.eq,high.w5,d1x0,d3x0,d5x0,d7x0,d8x0,d9x0,d11x0]
           ·linarith only[h.q.he.2,d2x1,d3x0,d9x0]
          ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d8x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,ie,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem UnitE512new69:EvenRules53 512 ⟨200002000,195814980,-260045952,68935919,84598156,-33654444,-90825871,0,28127667,2000,2791547,2854896,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,kz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,un,ue,hg,hw,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d1x0,d2x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d1x2,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,uv,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,uv,av,rb,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,uv,av,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,uv,av,rb,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hw,d4x0]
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
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,cm,hg,high.eq,high.w2,d1x0,d2x0,d4x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,cm,high.eq,high.w2,d1x0,d2x0,d3x1,d3x3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,lm,d0x0,d1x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d1x0,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d1x0,d3x1]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,high.eq,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,um,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,un,hg,la,high.eq,d0x0,d4x0,d5x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x1]
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,la,high.eq,d0x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0,d7x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0,d6x1,d6x3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d0x0,d1x0,d2x0,d3x0,d6x1,d6x2]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,d1x0,d2x0,d3x0,d6x1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,d1x0,d2x0,d3x0,d6x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,high.eq,d0x0,d3x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,d2x0,d3x1,d3x2,d3x3,d5x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d5x0]
       ·rcases step53 w (683) with d6x0|d6x0
        ·rcases step53 k (341) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d1x0,d3x2,d6x0,d7x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d3x2,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,d0x0,d3x1,d3x3,d4x2,d6x0,d8x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,d3x2,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d2x0,d3x3,d4x1,d4x2,d6x0,d7x0]
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d3x2,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d5x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,d3x2,d4x1,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d0x0,d2x0,d3x3,d4x1,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d4x3,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d2x0,d4x3,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d4x3,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d2x0,d4x3,d6x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x4,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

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
theorem pay71PriceProofE6463x253p0r0:EvenRules53 64 ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ut,yn,ezr,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,um,ut,ay,rb,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,ut,uv,yn,kz,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pole.1,h.pay.floor,ut,av,yn,rb,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[d0x0,d1x0,d2x0]
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·linarith only[d0x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 w (85) with d5x0|d5x0
       ·rcases step53 k (43) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.w5,d5x0,d6x0,d7x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hi,h.q.ha,un,av,yn,cm,hg,high.eq,d2x0,d3x1,d4x0,d5x0,d7x0]
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,un,yn,ie,lm,high.eq,d2x0,d3x1,d4x0,d5x0,d6x0,d7x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d6x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,un,av,yn,ya,hg,ie,high.eq,d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,un,ay,ie,lm,high.eq,high.w5,d2x0,d3x1,d5x0,d6x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,ie,lm,high.eq,high.w2,d2x0,d3x1,d5x0,d5x1]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,ie,lm,high.eq,high.w2,d2x0,d3x1,d5x0,d5x1]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,cm,ie,lm,high.eq,high.w2,d2x0,d3x1,d5x1]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.1,h.b0,h.so,h.pay.pos,um,uv,ay,cm,hg,ie,high.eq,d0x0,d1x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,uv,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x1]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,ie,lm,high.eq,d0x0,d0x1,d1x2,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,ie,lm,high.eq,d0x0,d0x1,d1x2,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,cm,ie,lm,high.eq,d0x0,d0x1,d1x2,d3x1]
  ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
   ·rcases step53 r (42) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,yn,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0,d5x0]
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d4x0,d4x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d1x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d1x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,high.eq,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,ut,yn,ie,high.eq,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,yn,ie,high.eq,d0x3,d1x0,d2x0,d3x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[ay,d3x1,d4x0]
      ·rcases step53 k (44) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,d3x1,d4x0,d6x0]
        ·linarith only[high.eq,d0x1,d1x0,d2x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 a (2) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,hg,high.eq,d3x1,d5x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ie,high.eq,d1x0,d2x0,d3x3,d4x0,d7x0,d8x0]
         ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[hg,high.eq,d0x1,d1x0,d7x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.he.2,hg,high.eq,d5x0,d6x0,d7x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,d2x0,d3x3,d6x0,d9x0,d10x0,d11x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.he.2,hg,high.eq,d5x0,d6x0,d7x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,high.eq,d0x1,d2x0,d3x3,d6x0,d9x0,d10x0,d11x0]
          ·linarith only[d7x0,d8x1]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,hg,ie,high.eq,d3x1,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,high.eq,d0x1,d2x0,d3x3,d6x0,d7x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,d3x2,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d3x3,d4x0,d5x0]
      ·linarith only[d3x1,d4x1]
    ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,d0x1,d0x3,d2x0,d2x1]
    ·rcases step53 k (129) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (8) with d4x0|d4x0
      ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,d0x1,d2x0,d2x1,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,high.w5,d0x1,d2x0,d3x0,d4x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,yn,ay,ie,high.eq,d0x3,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,ie,high.eq,high.w2,d0x1,d0x3,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,cm,hg,high.eq,d0x1,d0x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,yn,lm,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d3x0,d4x1,d4x2,d4x3]
      ·rcases step53 i (0) with d5x0|d5x0
       ·rcases step53 a (18) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (25) with d8x0|d8x0
          ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x1,d1x0,d2x0,d3x0,d4x3,d5x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d3x0,d4x3,d7x0,d8x0]
         ·rcases step53 w (93) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ya,hg,high.eq,d1x0,d2x0,d4x3,d5x0,d7x0,d8x0]
          ·linarith only[high.eq,high.w5,d0x1,d1x0,d3x0,d5x0,d6x0,d8x0]
        ·rcases step53 p (52) with d7x0|d7x0
         ·linarith only[h.pay.floor,high.eq,high.w5,d0x1,d1x0,d2x0,d3x0,d5x0,d6x0,d7x0]
         ·rcases step53 k (55) with d8x0|d8x0
          ·linarith only[high.eq,high.w5,d0x1,d1x0,d2x0,d3x0,d5x0,d6x0,d8x0]
          ·rcases step53 a (19) with d9x0|d9x0
           ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d5x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d0x1,d1x0,d3x0,d5x0,d8x0,d9x0]
       ·linarith only[h.q.he.2,d0x1,d1x0,d5x0]
     ·linarith only[h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,ut,yn,lm,high.eq,d0x1,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,ut,yn,lm,high.eq,d0x1,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hi,h.pay.pos,h.pay.pole.1,ut,yn,ya,cm,lm,high.eq,d0x1,d0x3,d1x0,d3x1]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases step53 k (43) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,lm,high.w5,d1x0,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.he.1,ay,hg,high.eq,d0x1,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x3,d3x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[hg,high.eq,d0x1,d2x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x3,d3x0,d5x0,d6x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,d0x1,d0x3,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d3x0,d5x0,d6x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,d0x3,d1x0,d3x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases step53 k (43) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,lm,high.w5,d1x0,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.he.1,ay,hg,high.eq,d0x1,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x3,d3x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[hg,high.eq,d0x1,d2x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x3,d3x0,d5x0,d6x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,d0x1,d0x3,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d3x0,d5x0,d6x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,d0x3,d1x0,d3x1]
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
theorem pay72PriceProofE6463x494tr1:EvenRules53 256 ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,av,ay,ez,ezr,az,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,ezr,erz,d0x0,d2x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith only[d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,d0x0,d1x1,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d2x0,d3x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x2,d1x3,d2x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,ut,ay,rb,ez,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,uk,yn,hg,ie,d0x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,yn,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[d0x0,d1x0,d2x0]
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,cm,hg,ie,la,high.eq,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d0x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,high.w5,d2x0,d3x0,d4x0,d5x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,un,yn,ay,ie,lm,la,high.eq,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,un,yn,ay,ie,lm,la,high.eq,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,cm,ie,lm,la,high.eq,d2x0,d4x1]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·linarith only[d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d1x2,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,ay,hg,ie,high.eq,d0x0,d1x0,d1x2,d2x1,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x1,d4x0,d5x0]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,ie,lm,high.eq,d0x0,d1x0,d1x2,d2x1,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,ie,lm,high.eq,d0x0,d1x0,d1x2,d2x1,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,cm,ie,lm,high.eq,d0x0,d1x0,d1x2,d2x1,d4x1]
  ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (170) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,la,high.eq,d5x0]
       ·linarith only[high.eq,d0x1,d1x0,d2x0,d4x0,d5x0]
      ·rcases step53 r (170) with d5x0|d5x0
       ·linarith only[h.q.ha,hg,high.eq,d0x1,d1x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,d4x0,d6x0,d7x0]
         ·rcases step53 p (798) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,d0x1,d0x3,d2x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x1,d0x2,d2x0,d3x0,d5x0,d7x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,h.pay.floor,ut,yn,ie,high.eq,d2x0,d3x0,d4x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,d0x3,d2x0,d6x0,d7x0,d8x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,ut,ya,ie,high.eq,d2x0,d3x0,d4x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,d0x1,d0x3,d2x0,d3x0,d6x0,d8x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,hg,ie,high.eq,d3x0,d3x1,d3x5,d4x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,ie,high.eq,high.w2,d0x3,d2x0,d3x0,d3x1,d3x5,d4x0]
    ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,high.eq,high.w2,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d3x0]
     ·linarith only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,d0x1,d2x0,d2x1,d3x0]
    ·linarith only[h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,high.w2,d0x1,d0x2,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (341) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x2,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,ut,yn,cm,hg,high.eq,d0x3,d1x0,d2x0,d3x0,d4x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d0x0,d5x0]
       ·linarith only[h.q.he.2,lm,high.eq,d0x1,d1x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,d0x1,d0x2,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d4x0,d5x1,d5x2,d5x3,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[ay,d5x1,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d7x0|d7x0
         ·linarith only[h.q.he.2,hg,lm,d0x1,d1x0,d5x1,d7x0]
         ·rcases step53 k (171) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d0x2,d8x0,d9x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,high.w5,d0x1,d4x0,d7x0,d8x0,d9x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ay,d0x2,d3x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d4x0,d5x3,d7x0,d9x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,d0x1,d0x2,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (104) with d11x0|d11x0
             ·rcases step53 k (220) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·rcases step53 a (61) with d14x0|d14x0
                ·rcases step53 r (204) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (101) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d18x0|d18x0
                    ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d5x3,d10x0,d13x0,d18x0]
                    ·linarith only[h.q.hc,h.pay.pole.1,ut,ya,high.eq,high.w5,d1x0,d2x0,d4x0,d5x3,d10x0,d13x0,d17x0,d18x0]
                   ·linarith only[h.q.hi,ay,high.eq,d0x1,d1x0,d4x0,d10x0,d12x0,d16x0,d17x0]
                  ·linarith only[h.q.hc,h.pay.pole.1,ut,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d5x3,d10x0,d13x0,d15x0,d16x0]
                 ·linarith only[high.eq,d4x0,d10x0,d12x0,d14x0,d15x0]
                ·linarith only[high.eq,high.w5,d0x1,d1x0,d4x0,d10x0,d12x0,d13x0,d14x0]
               ·linarith only[h.q.he.2,d0x1,d1x0,d13x0]
              ·rcases step53 w (372) with d13x0|d13x0
               ·rcases step53 p (324) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,hg,high.eq,d1x0,d2x0,d5x3,d10x0,d12x0,d13x0,d14x0]
                ·rcases step53 a (68) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d5x3,d12x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,hg,high.eq,d1x0,d2x0,d11x0,d12x0,d13x0,d14x0,d15x0]
               ·linarith only[h.q.he.2,high.w5,d0x1,d1x0,d4x0,d11x0,d13x0]
             ·rcases step53 i (0) with d12x0|d12x0
              ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,d0x1,d1x0,d12x0]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,d0x1,d1x0,d2x0,d4x1]
    ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,high.eq,d0x1,d0x3,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d0x3,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,d1x0,d3x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,high.eq,d0x1,d0x3,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d0x3,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,d1x0,d3x1]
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
theorem pay71PriceProofE6463x267y2r7:EvenRules53 64 ⟨29360033351,21861400136,-24320391232,9081065351,10732944430,-19814009381,-11847722608,557389189,3881435836,30000000120,335497361,200,200,0,0,0,0⟩:=by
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
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,az,d0x0,d1x1,d1x3,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,d0x0,d1x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,erz,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,yn,hg,ie,hw]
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
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,yn,cm,lm,high.eq,high.w2,d0x0,d3x0,d5x1]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x2,d4x3,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d3x0,d4x1,d4x3,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d4x1]
    ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d2x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,yn,hg,ie,la,high.eq,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,av,yn,hg,la,high.eq,d2x0,d3x0,d4x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·linarith only[d4x0,d5x0,d6x0]
        ·rcases step53 k (38) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,yn,hg,ie,d3x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,ie,high.eq,d1x0,d2x0,d3x0,d6x0,d7x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,ay,hg,high.eq,d2x0,d4x0,d5x2]
      ·rcases step53 k (38) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,hg,ie,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ie,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d4x1,d5x0]
       ·rcases step53 r (52) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d2x0,d3x0,d4x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,hg,d2x0,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,ie,high.eq,d2x0,d4x2]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d5x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hi,high.eq,d0x0,d1x0,d3x0,d4x1,d4x2,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x2,d5x3]
       ·rcases step53 a (18) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (25) with d8x0|d8x0
          ·rcases step53 a (14) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (24) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 a (7) with d14x0|d14x0
                ·rcases step53 r (46) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d18x0|d18x0
                    ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d12x0,d18x0]
                    ·rcases step53 k (53) with d19x0|d19x0
                     ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x0,d4x1,d19x0]
                     ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ya,high.eq,high.w5,d1x0,d3x0,d5x3,d13x0,d17x0,d18x0,d19x0]
                   ·linarith only[h.q.hi,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d12x0,d16x0,d17x0]
                  ·rcases step53 p (141) with d17x0|d17x0
                   ·rcases splitGap53 h.q.hp (by decide) (22) with d18x0|d18x0
                    ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x0,d4x1,d16x0,d18x0]
                    ·linarith only[h.q.hi,d3x0,d4x1,d15x0,d18x0]
                   ·rcases splitGap53 h.q.hp (by decide) (22) with d18x0|d18x0
                    ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x0,d4x1,d16x0,d18x0]
                    ·linarith only[h.q.hi,d3x0,d4x1,d15x0,d18x0]
                 ·linarith only[high.eq,d1x0,d2x0,d12x0,d14x0,d15x0]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d15x0|d15x0
                 ·linarith only[ay,d14x0,d15x0]
                 ·rcases step53 e (0) with d16x0|d16x0
                  ·linarith only[h.q.hi,d3x0,d4x1,d16x0]
                  ·rcases step53 i (0) with d17x0|d17x0
                   ·linarith only[high.eq,high.w5,d1x0,d2x0,d12x0,d14x0,d16x0,d17x0]
                   ·linarith only[h.q.he.2,d3x0,d4x1,d17x0]
               ·linarith only[h.q.he.2,h.bi,d3x0,d4x1,d13x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d4x1,d5x3,d11x0,d12x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x3,d10x0,d11x0]
            ·rcases step53 r (50) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x0,d4x1,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,d1x0,d2x0,d3x0,d5x3,d8x0,d9x0,d10x0,d11x0]
           ·rcases step53 k (54) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d9x0,d10x0]
            ·rcases step53 p (74) with d11x0|d11x0
             ·rcases step53 a (15) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d5x3,d10x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,hg,high.eq,high.w5,d3x0,d4x1,d8x0,d12x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,hg,high.eq,high.w5,d3x0,d8x0,d9x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,h.bi,d3x0,d4x1,d12x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x3,d7x0,d8x0]
         ·rcases step53 w (93) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,d2x0,d3x0,d4x1,d5x3,d7x0,d8x0]
          ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d3x0,d4x1,d6x0,d8x0]
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 p (52) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hi,d3x0,d4x1,d9x0]
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,d1x0,d2x0,d6x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,d3x0,d4x1,d10x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hi,d3x0,d4x1,d9x0]
           ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x0,d6x0,d7x0,d8x0,d9x0]
         ·linarith only[h.q.he.2,h.bi,d3x0,d4x1,d7x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d3x1,d3x5]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,high.eq,high.w2,d1x1]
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
theorem pay71PriceProofE6463x177y0r3:EvenRules53 256 ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,erz,kz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw]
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
  ·rcases splitGap53 h.q.hp (by decide) (102) with d1x0|d1x0
   ·rcases step53 r (204) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d2x0]
    ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,cm,hg,la,high.eq,d0x0,d1x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d1x0,d2x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,d0x0,d1x0,d2x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d2x1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ay,ie,high.eq,high.w2,d0x0,d1x0,d2x1,d2x3]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x1,d4x2,d4x3]
      ·rcases splitGap53 h.q.hp (by decide) (104) with d5x0|d5x0
       ·rcases step53 a (68) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (103) with d8x0|d8x0
          ·rcases step53 k (220) with d9x0|d9x0
           ·rcases step53 a (61) with d10x0|d10x0
            ·rcases step53 r (204) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (101) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d14x0|d14x0
                ·rcases step53 k (219) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (99) with d16x0|d16x0
                  ·rcases step53 a (50) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (98) with d19x0|d19x0
                     ·rcases step53 k (218) with d20x0|d20x0
                      ·rcases step53 a (43) with d21x0|d21x0
                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d21x0]
                       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d20x0,d21x0]
                      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d19x0,d20x0]
                     ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d15x0,d18x0,d19x0]
                    ·rcases step53 r (198) with d19x0|d19x0
                     ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d18x0,d19x0]
                     ·linarith only[high.eq,d0x0,d1x0,d15x0,d17x0,d19x0]
                   ·rcases step53 k (218) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d17x0,d18x0]
                    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d16x0,d17x0,d18x0]
                  ·rcases step53 p (418) with d17x0|d17x0
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·linarith only[high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d15x0,d17x0,d19x0]
                     ·linarith only[h.q.he.2,d2x1,d3x0,d19x0]
                    ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d18x0]
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d15x0,d16x0,d17x0,d18x0]
                    ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d18x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d14x0,d15x0]
                ·rcases step53 k (219) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d3x0,d4x3,d13x0,d14x0,d15x0]
               ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d9x0,d12x0,d13x0]
              ·rcases step53 p (391) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d12x0,d14x0]
                ·linarith only[h.q.hi,d2x1,d3x0,d11x0,d14x0]
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d12x0,d14x0]
                ·linarith only[h.q.hi,d2x1,d3x0,d11x0,d14x0]
             ·linarith only[high.eq,d0x0,d1x0,d9x0,d10x0,d11x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with d11x0|d11x0
             ·linarith only[ay,d10x0,d11x0]
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,d2x1,d3x0,d12x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[high.eq,high.w5,d0x0,d1x0,d9x0,d10x0,d12x0,d14x0]
                ·linarith only[h.q.he.2,d2x1,d3x0,d14x0]
               ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d13x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d8x0,d9x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d7x0,d8x0]
         ·rcases step53 r (208) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d4x3,d5x0,d6x0,d7x0,d8x0]
        ·rcases step53 k (220) with d7x0|d7x0
         ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d6x0,d7x0]
         ·rcases step53 p (324) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,hg,high.eq,high.w5,d3x0,d5x0,d6x0,d7x0,d8x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d5x0,d6x0]
        ·rcases step53 p (314) with d7x0|d7x0
         ·rcases step53 w (373) with d8x0|d8x0
          ·linarith only[h.q.he.2,hg,high.eq,d0x0,d2x1,d3x0,d4x3,d5x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (105) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d6x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d10x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d9x0]
         ·rcases step53 w (373) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x1,d3x0,d4x3,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (105) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x1,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d9x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,d1x1]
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
theorem betterE64x72:EvenRules53 64 ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,kwz,d0x0]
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
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases splitGap53 h.q.hp (by decide) (25) with d1x0|d1x0
   ·rcases step53 k (37) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,la,high.eq,d2x0]
    ·linarith only[h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,un,yn,ya,cm,hg,la,high.eq,d0x0,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,cm,hg,high.eq,d0x0,d2x0,d3x0]
     ·rcases step53 k (38) with d4x0|d4x0
      ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,cm,hg,ie,d1x0,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,cm,hg,d0x0,d3x0,d4x0,d5x0]
       ·linarith only[d2x0,d5x4]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 k (38) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,hg,ie,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,la,hw,high.eq,d0x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[ay,d2x1,d3x0]
     ·rcases step53 r (52) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d0x0,d1x0,d2x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (26) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,d0x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ie,lm,high.eq,d0x0,d1x0,d6x0,d7x0]
         ·rcases splitGap53 h.modT (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,un,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d7x0,d8x0,d9x0]
           ·linarith only[ay,high.eq,d0x0,d1x0,d5x0,d6x0,d7x0,d9x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,un,lm,high.eq,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·linarith only[ay,high.eq,d0x0,d1x0,d5x0,d6x0,d7x0,d9x0]
        ·rcases splitGap53 h.modT (by decide) (22) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d2x0,d4x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,d1x0,d2x0,d5x0,d6x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (22) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d8x0]
          ·linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d6x0,d7x0,d8x0]
         ·rcases step53 r (44) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (24) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d6x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0,d9x0]
        ·rcases step53 p (47) with d7x0|d7x0
         ·rcases step53 a (6) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 T (83) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,d0x0,d1x0,d4x1,d7x0,d8x0,d9x0]
           ·rcases step53 k (53) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d7x0,d9x0,d10x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (21) with d9x0|d9x0
           ·rcases step53 p (48) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.he.1,h.pay.floor,un,ay,high.eq,high.w5,d1x0,d4x1,d8x0,d9x0,d10x0,d11x0]
             ·rcases step53 T (83) with d12x0|d12x0
              ·linarith only[h.q.he.1,h.q.hv.1,un,ie,high.eq,high.w5,d0x0,d1x0,d4x1,d8x0,d10x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,high.eq,high.w5,d1x0,d2x0,d7x0,d8x0,d11x0,d12x0]
            ·rcases step53 r (47) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,high.w5,d1x0,d2x0,d4x1,d8x0,d9x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,d0x0,d1x0,d2x0,d4x1,d9x0,d11x0,d12x0]
              ·rcases step53 T (83) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,d1x0,d2x0,d8x0,d10x0,d11x0,d13x0]
           ·rcases step53 w (88) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,d1x0,d2x0,d6x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d1x0,d2x0,d8x0,d9x0,d10x0]
     ·rcases h.high72 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1,d4x2⟩
      ·linarith only[d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·rcases step53 p (158) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,d0x0,d1x0,d3x1,d3x3,d4x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,hg,high.eq,d0x0,d2x0,d3x1,d3x2,d4x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x3,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·rcases step53 r (42) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d3x1,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x2,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d4x2,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.pay.pole.1,un,hg,high.eq,d0x0,d3x2,d4x2,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,high.eq,high.w2,d0x0,d1x0,d2x0,d3x1,d4x2,d6x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (20) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d4x2,d6x0,d7x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x2,d5x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x0,d3x1,d3x3,d4x0,d5x0,d6x0]
       ·linarith only[h.q.he.2,h.bi,d2x0,d3x1,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2,d4x3]
      ·rcases h.better72 high.toHigh53 with d5x0|d5x0|d5x0|d5x0|d5x0|d5x0
       ·linarith only[d3x0,d5x0]
       ·linarith only[h.q.he.2,d2x0,d3x1,d5x0]
       ·linarith only[d4x1,d5x0]
       ·linarith only[h.q.hi,d2x0,d3x1,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d4x1,d4x3,d5x0]
       ·rcases step53 r (44) with d6x0|d6x0
        ·rcases step53 a (2) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
          ·linarith only[ay,d4x1,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·linarith only[h.q.he.2,hg,lm,d2x0,d3x1,d4x1,d9x0]
           ·linarith only[h.q.hi,d2x0,d3x1,d6x0,d9x0]
         ·linarith only[h.q.he.2,hg,lm,d2x0,d3x1,d6x0,d7x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d4x3,d6x0,d7x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hi,d2x0,d3x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d6x0,d8x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d3x3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d3x3]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d2x4,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1,d3x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x0,d2x1,d3x2]
     ·linarith only[ie,high.w2,d2x0,d2x1,d3x1]
     ·linarith only[ie,high.w2,d2x0,d2x1,d3x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x98:EvenRules53 1024 ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩:=by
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
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,hg,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,un,ut,ue,hg,d2x0,d3x0,d4x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,re,un,ut,hg,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hw,d2x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,un,ut,hg,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,hw,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hg,hw,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,hw,d0x0,d5x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hg,d1x0,d2x0,d3x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d3x0,d4x0,d5x0,d5x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d4x0]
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
   ·rcases splitGap53 h.q.hp (by decide) (409) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d1x0,d2x0,d3x0]
     ·rcases step53 w (1229) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.ha,h.b0,un,ut,cm,hg,la,high.eq,d0x0,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d1x0,d2x0,d4x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,cm,hg,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,hg,lm,d3x0,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hi,h.bi,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 k (853) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.bi,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d7x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
        ·rcases step53 p (6802) with d7x0|d7x0
         ·rcases step53 k (853) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,un,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.2,h.bi,un,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d9x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,lm,high.eq,d0x0,d2x0,d5x1,d6x0,d7x0,d8x0]
         ·rcases step53 k (853) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,un,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.2,h.bi,un,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d9x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,lm,high.eq,d0x0,d2x0,d4x0,d6x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·rcases step53 k (853) with d8x0|d8x0
          ·rcases step53 p (6784) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d6x0,d7x0,d8x0,d10x0]
            ·rcases step53 k (852) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (342) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.eq,high.w5,d0x0,d2x0,d5x1,d9x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d8x0,d12x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d6x0,d7x0,d8x0,d10x0]
            ·rcases step53 k (852) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (342) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.w5,d0x0,d2x0,d4x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d8x0,d12x0]
          ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
           ·rcases step53 w (1367) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ya,hg,high.eq,d0x0,d4x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.w5,d0x0,d2x0,d4x0,d8x0,d9x0,d10x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d2x0,d4x0,d8x0,d9x0,d10x0]
            ·rcases step53 k (854) with d11x0|d11x0
             ·rcases step53 p (6790) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d5x1,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.w5,d0x0,d1x0,d2x0,d4x0,d8x0,d13x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d10x0,d11x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.w5,d0x0,d1x0,d2x0,d4x0,d8x0,d13x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,high.w5,d0x0,d1x0,d2x0,d4x0,d11x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x0,d2x0,d3x2]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·rcases step53 k (853) with d5x0|d5x0
       ·linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·linarith only[h.q.he.2,hg,lm,d0x0,d3x1,d4x1,d5x0]
       ·rcases step53 p (3352) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d7x0]
         ·rcases step53 a (4) with d8x0|d8x0
          ·linarith only[high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d8x0]
          ·rcases step53 r (685) with d9x0|d9x0
           ·linarith only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d10x0,d11x0]
             ·rcases step53 k (854) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d13x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0,d7x0]
         ·rcases step53 k (853) with d8x0|d8x0
          ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
           ·rcases step53 p (3356) with d10x0|d10x0
            ·rcases step53 a (4) with d11x0|d11x0
             ·linarith only[h.q.he.2,high.eq,d0x0,d2x0,d3x1,d4x3,d5x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d9x0,d11x0]
            ·rcases step53 w (1367) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d5x0,d8x0,d11x0]
             ·linarith only[h.q.he.2,high.w5,d0x0,d2x0,d3x1,d9x0,d11x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 k (854) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d12x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d11x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d5x0]
       ·rcases step53 r (684) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ya,hg,ie,lm,d4x0,d5x0,d6x0]
        ·rcases step53 k (852) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d7x0]
         ·rcases step53 p (6777) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3,d6x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 k (853) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d3x2,d6x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d3x2,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d5x0]
       ·rcases step53 r (684) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ya,hg,ie,lm,d4x0,d5x0,d6x0]
        ·rcases step53 k (852) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d7x0]
         ·rcases step53 p (6777) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3,d6x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 k (853) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d3x2,d6x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d3x2,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 w (4096) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (1023) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith only[h.q.hi,h.bi,h.so,un,ut,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
     ·rcases step53 k (2048) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ay,ie,lm,high.eq,d2x0,d3x0,d5x0]
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.b0,h.so,d3x0,d4x0,d6x0]
        ·rcases step53 w (4097) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.bi,h.so,un,ut,ya,high.eq,d0x0,d2x0,d2x1,d5x0,d6x0,d7x0]
         ·rcases step53 r (2049) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d7x0,d8x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,high.w5,d2x0,d2x1,d4x0,d6x0,d8x0]
      ·rcases step53 r (2050) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (1024) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.bi,un,ut,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hi,h.bi,un,ut,high.w5,d0x0,d2x0,d2x1,d4x0,d5x0,d6x0]
       ·rcases step53 w (4098) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hi,h.bi,un,ut,d0x0,d2x0,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,high.w5,d0x0,d2x0,d2x1,d6x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
