import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false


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
theorem pay71PriceProofE6463x328p0r1:EvenRules53 128 ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩:=by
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
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,un,yn,ez,d0x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,yn,ezr,d0x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,erz,d0x0,d2x0,d3x0]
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
    ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x3,d2x0]
   ·rcases step53 a (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,ut,ay,rb,ez,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,ez,kwz,d0x0]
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
    ·rcases step53 r (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d3x0,d4x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d0x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.pay.floor,un,yn,cm,ie,high.eq,high.w2,d3x0,d4x0,d5x1]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d5x0|d5x0
       ·linarith only[h.q.he.2,d3x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·rcases step53 w (154) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (50) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,d7x0,d8x0]
          ·rcases step53 k (76) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,yn,hg,ie,la,high.eq,d2x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,yn,hg,ie,la,high.eq,d2x0,d6x0,d9x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ay,ie,high.eq,d2x0,d4x0,d6x0,d7x0]
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith only[d0x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,high.w5,d4x0,d6x0,d7x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,un,yn,ay,ie,lm,la,high.eq,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,un,yn,ay,ie,lm,la,high.eq,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,un,yn,ay,cm,ie,lm,la,high.eq,d2x0,d4x1]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·linarith only[d0x0,d2x0]
    ·rcases step53 r (86) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d1x2,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases step53 T (2) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x2,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,uv,ay,high.eq,d0x1,d1x0,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x2,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.floor,uv,ay,high.eq,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0,d8x0]
        ·rcases step53 k (85) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·rcases step53 T (2) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (51) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ay,hg,ie,high.eq,d0x0,d1x2,d8x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (51) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ay,hg,ie,high.eq,d1x2,d8x0,d9x0,d10x0]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d6x0,d7x0,d8x0]
         ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x1,d4x0,d5x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x1,d4x0,d5x0,d6x0,d8x0,d9x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,uv,ay,high.eq,d1x0,d2x1,d4x0,d5x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,uv,ay,high.eq,d1x0,d2x1,d4x0,d5x0,d6x0,d9x0]
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·linarith only[d3x0,d6x0,d7x0]
         ·rcases step53 k (86) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,hg,ie,high.eq,d0x0,d5x0,d6x0,d9x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d7x0,d8x0,d9x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.floor,uv,ay,high.eq,d1x0,d2x1,d4x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,uv,ay,ie,high.eq,high.w5,d1x0,d2x1,d4x0,d7x0,d9x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·rcases step53 k (85) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,ya,hg,ie,high.eq,d1x0,d2x1,d5x0,d6x0,d7x0,d9x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d8x0,d9x0]
          ·rcases step53 p (1) with d9x0|d9x0
           ·rcases step53 r (87) with d10x0|d10x0
            ·linarith only[ya,hg,lm,high.w5,d1x0,d2x1,d5x0,d6x0,d7x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (43) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,d0x1,d1x0,d2x1,d4x0,d6x0,d7x0,d8x0,d9x0,d11x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.so,um,uv,ay,high.eq,d0x1,d2x1,d4x0,d6x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,uv,ie,high.eq,high.w5,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0,d10x0]
         ·rcases step53 k (85) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (43) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x2,d9x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d8x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,ya,hg,ie,high.eq,d1x0,d5x0,d7x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d8x0,d9x0,d10x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.floor,uv,ay,high.eq,d1x0,d2x1,d4x0,d6x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0,d9x0]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,ie,lm,high.eq,d0x0,d1x0,d1x2,d2x1,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,ie,lm,high.eq,d0x0,d1x0,d1x2,d2x1,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,cm,ie,lm,high.eq,d0x0,d1x0,d1x2,d2x1,d4x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (154) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,d2x0,d3x0]
     ·rcases step53 k (76) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hg,ie,la,hw,high.eq,d5x0]
       ·linarith only[h.q.hv.1,h.b0,h.so,ie,d2x0,d3x0,d4x0,d5x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (102) with d6x0|d6x0
        ·linarith only[h.q.ha,hg,high.eq,d1x0,d4x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·linarith only[h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,cm,hg,d2x0,d4x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,cm,hg,high.eq,d2x0,d4x0,d5x0,d7x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,cm,hg,ie,high.eq,d1x0,d5x0,d5x1,d5x5]
    ·rcases step53 k (76) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,hg,ie,high.eq,d1x0,d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,hg,ie,high.eq,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,cm,ie,high.eq,d1x0,d2x0,d4x0,d4x1,d4x5]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases step53 p (373) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,d0x1,d1x0,d2x0,d3x0]
    ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,high.eq,high.w2,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d3x0]
     ·linarith only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,d0x1,d2x0,d2x1,d3x0]
    ·linarith only[h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,high.w2,d0x1,d0x2,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hi,ay,high.eq,d0x1,d0x2,d1x0,d3x0,d4x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,d0x1,d0x2,d6x0]
        ·rcases h.highCash64 high.toHigh53 with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
         ·linarith only[d0x0,d7x0]
         ·linarith only[d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d4x0,d5x0,d6x0,d7x2,d7x3]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with d8x0|d8x0
          ·rcases step53 r (104) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (51) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·rcases step53 a (31) with d12x0|d12x0
              ·rcases step53 r (102) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (50) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d16x0|d16x0
                  ·rcases step53 k (109) with d17x0|d17x0
                   ·rcases splitGap53 h.q.hp (by decide) (48) with d18x0|d18x0
                    ·rcases step53 a (20) with d19x0|d19x0
                     ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d6x0,d7x3,d11x0,d19x0]
                     ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d4x0,d6x0,d7x3,d11x0,d18x0,d19x0]
                    ·linarith only[high.w5,d0x1,d1x0,d4x0,d6x0,d11x0,d17x0,d18x0]
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d4x0,d7x3,d16x0,d17x0]
                  ·rcases step53 k (109) with d17x0|d17x0
                   ·linarith only[ya,high.eq,high.w5,d0x1,d1x0,d4x0,d6x0,d11x0,d16x0,d17x0]
                   ·rcases step53 p (196) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d4x0,d7x3,d11x0,d15x0,d17x0,d18x0]
                    ·rcases step53 w (183) with d19x0|d19x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ya,hg,high.eq,d1x0,d2x0,d7x3,d16x0,d17x0,d19x0]
                     ·linarith only[h.q.he.2,high.w5,d4x0,d11x0,d15x0,d19x0]
                 ·linarith only[h.q.hi,d0x1,d1x0,d13x0,d15x0]
                ·rcases step53 p (181) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (50) with d16x0|d16x0
                  ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d11x0,d14x0,d16x0]
                  ·linarith only[h.q.hi,d0x1,d1x0,d13x0,d16x0]
                 ·rcases splitGap53 h.q.hp (by decide) (50) with d16x0|d16x0
                  ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d11x0,d14x0,d16x0]
                  ·linarith only[h.q.hi,d0x1,d1x0,d13x0,d16x0]
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d4x0,d6x0,d7x3,d12x0,d13x0]
              ·linarith only[h.q.he.2,hg,high.eq,high.w5,d10x0,d11x0,d12x0]
             ·linarith only[h.q.he.2,d0x1,d1x0,d11x0]
            ·linarith only[h.q.hi,d0x1,d1x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d4x0,d6x0,d7x3,d8x0,d9x0]
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 k (110) with d10x0|d10x0
            ·linarith only[ya,high.eq,high.w5,d0x1,d1x0,d4x0,d6x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (52) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d8x0,d9x0,d11x0]
             ·rcases step53 a (38) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,d0x1,d1x0,d2x0,d4x0,d6x0,d11x0,d12x0]
              ·rcases step53 p (141) with d13x0|d13x0
               ·rcases step53 a (39) with d14x0|d14x0
                ·linarith only[h.pay.floor,high.eq,high.w5,d0x1,d1x0,d4x0,d9x0,d10x0,d13x0,d14x0]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (19) with d15x0|d15x0
                 ·linarith only[ay,d14x0,d15x0]
                 ·rcases splitGap53 h.q.hp (by decide) (53) with d16x0|d16x0
                  ·linarith only[h.q.he.2,hg,high.eq,high.w5,d9x0,d14x0,d16x0]
                  ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d6x0,d9x0,d16x0]
               ·rcases step53 e (0) with d14x0|d14x0
                ·linarith only[h.q.hi,d0x1,d1x0,d14x0]
                ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d4x0,d10x0,d11x0,d13x0,d14x0]
           ·linarith only[h.q.he.2,d0x1,d1x0,d9x0]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,d0x1,d1x0,d2x0,d4x1]
    ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.1,ay,high.eq,d0x1,d1x0,d2x0,d3x0]
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases step53 w (172) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d0x1,d1x0,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d7x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,d0x1,d0x3,d6x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d1x0,d2x0,d6x0]
       ·linarith only[ie,high.w2,d0x1,d5x0,d5x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d3x0]
     ·rcases step53 k (255) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d0x1,d2x0,d3x0,d4x0]
      ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,d0x1,d0x2,d2x0,d2x1,d3x0,d4x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,ie,lm,high.eq,d0x1,d2x1]
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.1,ay,high.eq,d0x1,d1x0,d2x0,d3x0]
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases step53 w (172) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d0x1,d1x0,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d7x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,d0x1,d0x3,d6x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d1x0,d2x0,d6x0]
       ·linarith only[ie,high.w2,d0x1,d5x0,d5x1]
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d3x0]
     ·rcases step53 k (255) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d0x1,d2x0,d3x0,d4x0]
      ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,d0x1,d0x2,d2x0,d2x1,d3x0,d4x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,ie,lm,high.eq,d0x1,d2x1]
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
theorem pay71PriceProofE6463x443p0r11:EvenRules53 512 ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩:=by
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
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,yn,ez,ezr,d0x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,yn,ezr,d0x0,d2x0,d3x0,d4x0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 e (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,yn,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,yn,ez,erz,d0x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pos,uv,uk,ay,ez,ezr,az,d0x0,d2x0,d4x0,d4x2]
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,ut,ay,ez,d0x0,d1x0,d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ay,ez,erz,d0x0,d1x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith only[d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,ay,d0x0,d1x0,d1x1,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ez,erz,d0x0,d1x0,d2x0,d3x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ay,ez,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,ut,ay,ez,erz,d0x0,d1x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ay,ez,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ay,ez,erz,d0x0,d1x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ay,ez,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,ut,ay,ez,erz,d0x0,d1x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ay,ez,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,ut,ay,ez,erz,d0x0,d1x0,d1x1,d1x3,d2x0]
   ·rcases step53 a (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,ut,ay,ez,d0x0,d1x0,d1x1,d1x2,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ay,ez,d0x0,d1x0,d1x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,ut,ay,rb,ez,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases splitMultiple53 hb0 (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,yn,hg,ie,hw,d0x0,d1x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,yn,hg,ie,hw,d0x0,d1x0]
  ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
   ·linarith only[d0x1,d1x0]
   ·rcases step53 T (2) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,uk,ay,hg,ie,d0x0,d0x2,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,hg,ie,hw,d0x0,d0x2,d1x1,d2x0,d3x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·linarith only[um,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ur,ay,hg,ie,hw,d0x0,d0x2,d3x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[d0x0,d1x0,d2x0]
    ·rcases step53 r (341) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d3x0,d4x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d1x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,yn,cm,hg,ie,high.eq,high.w2,d3x0,d4x0,d5x1]
     ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
      ·linarith only[h.q.he.2,d3x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (204) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,yn,cm,hg,la,high.eq,d0x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,cm,hg,ie,d0x0,d2x0,d5x0,d6x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d1x0,d6x0]
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d4x0,d5x0,d6x1,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,yn,ie,lm,la,high.eq,d0x0,d2x0,d7x0,d7x1]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,yn,ie,lm,la,high.eq,d0x0,d2x0,d7x0,d7x1]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ay,cm,ie,lm,la,high.eq,d0x0,d2x0,d7x1]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (204) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,yn,cm,hg,la,high.eq,d0x0,d2x0,d3x0]
     ·rcases step53 a (0) with d4x0|d4x0
      ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,cm,hg,ie,high.eq,d0x0,d3x0,d4x0]
      ·rcases step53 k (307) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ay,cm,hg,ie,high.eq,d0x0,d2x0,d3x0,d5x0]
       ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,cm,hg,ie,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,yn,high.eq,d0x0,d1x1,d1x2,d1x3,d2x0,d3x0]
     ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,yn,ie,la,high.eq,high.w2,d0x0,d1x1,d3x0,d3x1]
     ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,yn,ie,la,high.eq,high.w2,d0x0,d1x1,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,yn,cm,ie,la,high.eq,high.w2,d0x0,d1x1,d1x2,d3x1]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases step53 b (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,d1x1,d2x0,d4x0]
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hi,ay,high.eq,d1x1,d1x2,d2x0,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,yn,lm,la,high.eq,d0x0,d1x1,d2x0,d3x0,d7x0,d7x1]
         ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,yn,lm,la,high.eq,d0x0,d1x1,d2x0,d3x0,d7x0,d7x1]
         ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,yn,cm,lm,la,high.eq,d0x0,d1x1,d2x0,d3x0,d7x1]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d1x2,d5x0,d7x0]
         ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,high.eq,d0x0,d1x1,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ya,lm,high.eq,d0x0,d1x1,d2x0,d3x0,d6x0,d8x0,d8x1]
          ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ya,lm,high.eq,d0x0,d1x1,d2x0,d3x0,d6x0,d8x0,d8x1]
          ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ya,cm,lm,high.eq,d0x0,d1x1,d2x0,d3x0,d6x0,d8x1]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ay,cm,hg,high.eq,d0x0,d1x1,d1x2,d6x0]
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·rcases h.highCash64 high.toHigh53 with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
          ·linarith only[d1x0,d8x0]
          ·linarith only[d5x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ay,high.eq,d0x0,d1x1,d2x0,d3x0,d5x0,d6x0,d7x0,d8x2,d8x3]
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 p (663) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,d1x1,d2x0,d6x0,d7x0,d8x3,d9x0,d10x0]
            ·rcases step53 a (140) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with d12x0|d12x0
              ·rcases step53 w (744) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (208) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (67) with d15x0|d15x0
                 ·rcases step53 k (441) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.pay.pole.1,ay,high.eq,high.w5,d0x0,d1x1,d2x0,d3x0,d6x0,d7x0,d8x3,d9x0,d16x0]
                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ay,high.eq,high.w5,d0x0,d2x0,d3x0,d7x0,d8x3,d15x0,d16x0]
                 ·rcases step53 k (441) with d16x0|d16x0
                  ·linarith only[ya,high.eq,high.w5,d1x1,d2x0,d6x0,d7x0,d9x0,d15x0,d16x0]
                  ·rcases step53 p (696) with d17x0|d17x0
                   ·linarith only[h.q.he.2,high.eq,high.w5,d2x0,d7x0,d8x3,d9x0,d14x0,d16x0,d17x0]
                   ·rcases step53 w (743) with d18x0|d18x0
                    ·rcases step53 p (699) with d19x0|d19x0
                     ·linarith only[h.q.he.2,hg,high.eq,d2x0,d6x0,d8x3,d9x0,d16x0,d18x0,d19x0]
                     ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ya,hg,high.eq,d0x0,d2x0,d3x0,d14x0,d15x0,d16x0,d18x0,d19x0]
                    ·linarith only[h.q.he.2,high.w5,d7x0,d9x0,d14x0,d18x0]
                ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ay,hg,high.eq,d0x0,d1x1,d2x0,d3x0,d6x0,d8x3,d13x0,d14x0]
               ·linarith only[ay,high.eq,high.w5,d1x1,d2x0,d7x0,d9x0,d12x0,d13x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,d1x1,d2x0,d13x0]
               ·rcases step53 k (442) with d14x0|d14x0
                ·linarith only[ya,high.eq,high.w5,d6x0,d7x0,d9x0,d12x0,d13x0,d14x0]
                ·rcases step53 p (680) with d15x0|d15x0
                 ·linarith only[h.q.he.2,high.eq,high.w5,d2x0,d7x0,d8x3,d9x0,d11x0,d14x0,d15x0]
                 ·rcases step53 r (419) with d16x0|d16x0
                  ·linarith only[ya,hg,high.eq,high.w5,d9x0,d12x0,d13x0,d16x0]
                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,d0x0,d2x0,d3x0,d6x0,d7x0,d8x3,d11x0,d12x0,d16x0]
             ·rcases splitGap53 h.q.hp (by decide) (209) with d12x0|d12x0
              ·linarith only[h.q.he.2,hg,high.eq,high.w5,d9x0,d11x0,d12x0]
              ·rcases step53 k (442) with d13x0|d13x0
               ·linarith only[high.w5,d1x1,d2x0,d6x0,d7x0,d9x0,d12x0,d13x0]
               ·rcases step53 p (668) with d14x0|d14x0
                ·rcases step53 w (746) with d15x0|d15x0
                 ·linarith only[h.pay.floor,high.eq,d1x1,d2x0,d7x0,d9x0,d12x0,d13x0,d14x0,d15x0]
                 ·rcases splitGap53 h.q.hp (by decide) (210) with d16x0|d16x0
                  ·linarith only[h.q.he.2,high.w5,d7x0,d9x0,d15x0,d16x0]
                  ·rcases step53 a (146) with d17x0|d17x0
                   ·linarith only[h.pay.floor,high.eq,d1x1,d2x0,d6x0,d7x0,d9x0,d14x0,d16x0,d17x0]
                   ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ay,high.eq,high.w5,d0x0,d1x1,d2x0,d3x0,d7x0,d9x0,d13x0,d17x0]
                ·rcases step53 e (0) with d15x0|d15x0
                 ·linarith only[h.q.hi,d1x1,d2x0,d15x0]
                 ·rcases step53 w (746) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,ay,high.eq,d0x0,d2x0,d3x0,d7x0,d12x0,d13x0,d15x0,d16x0]
                  ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ay,high.eq,high.w5,d0x0,d2x0,d3x0,d7x0,d13x0,d14x0,d15x0,d16x0]
           ·linarith only[h.q.he.2,d1x1,d2x0,d9x0]
         ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ay,lm,high.eq,d0x0,d1x1,d2x0,d3x0,d5x0,d7x0,d7x1]
         ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ay,lm,high.eq,d0x0,d1x1,d2x0,d3x0,d5x0,d7x0,d7x1]
         ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ay,cm,lm,high.eq,d0x0,d1x1,d2x0,d3x0,d5x0,d7x1]
     ·linarith only[h.q.he.2,h.bi,d1x1,d2x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
   ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d1x1,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d3x0]
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases step53 w (684) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d1x1,d2x0,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,high.eq,d1x1,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,high.eq,d1x1,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,high.eq,d1x1,d4x0,d7x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d1x1,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,d4x0,d7x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ay,cm,hg,ie,high.eq,d0x0,d1x1,d1x3,d6x0]
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,d0x0,d1x3,d2x0,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ya,ie,lm,high.eq,d0x0,d3x0,d7x0,d7x1]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ya,ie,lm,high.eq,d0x0,d3x0,d7x0,d7x1]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ya,cm,ie,lm,high.eq,d0x0,d3x0,d7x1]
       ·linarith only[ie,high.w2,d1x1,d5x0,d5x1]
   ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d1x1,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d3x0]
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases step53 w (684) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d1x1,d2x0,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,high.eq,d1x1,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,high.eq,d1x1,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,high.eq,d1x1,d4x0,d7x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d1x1,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,d4x0,d7x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ay,cm,hg,ie,high.eq,d0x0,d1x1,d1x3,d6x0]
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,d0x0,d1x3,d2x0,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ya,ie,lm,high.eq,d0x0,d3x0,d7x0,d7x1]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ya,ie,lm,high.eq,d0x0,d3x0,d7x0,d7x1]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ya,cm,ie,lm,high.eq,d0x0,d3x0,d7x1]
       ·linarith only[ie,high.w2,d1x1,d5x0,d5x1]
  ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
   ·linarith only[d0x1,d1x0]
   ·rcases step53 r (342) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d0x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
      ·rcases step53 T (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d0x2,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.bi,ay,cm,ie,lm,high.eq,d0x0,d0x2,d1x1,d4x0,d5x0,d6x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d0x2,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.pay.floor,ay,cm,ie,lm,high.eq,d0x0,d0x2,d1x1,d4x0,d6x0]
      ·rcases step53 k (341) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ay,cm,hg,ie,high.eq,d0x0,d0x2,d1x1,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,lm,high.w5,d0x2,d5x0,d6x0]
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x0,d1x1,d3x0,d5x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x0,d1x1,d3x0,d4x0,d6x0,d7x0,d8x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,uv,ay,ie,high.eq,d0x0,d1x1,d3x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,uv,ay,ie,high.eq,d0x0,d1x1,d3x0,d4x0,d6x0,d8x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ay,ie,lm,high.eq,d0x0,d0x2,d1x1,d6x0,d6x1]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ay,ie,lm,high.eq,d0x0,d0x2,d1x1,d6x0,d6x1]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ay,cm,ie,lm,high.eq,d0x0,d0x2,d1x1,d6x1]
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
        ·linarith only[d2x0,d5x0,d6x0]
        ·rcases step53 k (342) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,cm,hg,ie,high.eq,d0x1,d3x0,d5x0,d8x0]
          ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,lm,high.w5,d0x2,d7x0,d8x0]
         ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
          ·rcases splitGap53 h.q.hp (by decide) (172) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[hg,high.eq,d0x2,d5x0,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,d0x0,d1x1,d4x0,d6x0,d8x0,d10x0]
           ·rcases step53 k (343) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x0,d1x1,d4x0,d7x0,d8x0,d11x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d8x0,d9x0,d10x0,d12x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,uv,ay,high.eq,d0x0,d1x1,d4x0,d7x0,d8x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d8x0,d9x0,d10x0,d12x0]
            ·rcases step53 r (347) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (173) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[hg,high.eq,d0x2,d10x0,d11x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,d0x0,d1x1,d4x0,d8x0,d9x0,d13x0]
              ·linarith only[h.q.he.1,d11x0,d12x0]
             ·rcases step53 w (688) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x0,d1x1,d4x0,d8x0,d10x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x0,d1x1,d4x0,d8x0,d11x0,d13x0,d14x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x0,d1x1,d4x0,d8x0,d10x0,d12x0,d14x0]
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,d0x0,d1x1,d4x0,d8x0,d11x0,d12x0,d13x0,d14x0]
              ·rcases step53 k (344) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.b0,h.so,ie,d5x0,d12x0,d13x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d14x0|d14x0
                ·rcases step53 r (349) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (174) with d16x0|d16x0
                  ·linarith only[h.q.hv.1,ie,high.w5,d5x0,d8x0,d12x0,d16x0]
                  ·linarith only[h.q.he.1,d15x0,d16x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[ay,high.eq,d8x0,d12x0,d13x0,d14x0,d16x0]
                  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d0x0,d1x1,d4x0,d8x0,d14x0,d15x0,d16x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,uv,ay,high.eq,d0x0,d1x1,d4x0,d8x0,d13x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,ya,ie,high.eq,high.w5,d0x0,d1x1,d4x0,d8x0,d14x0,d15x0]
          ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,ie,high.eq,high.w5,d0x1,d3x0,d5x0,d8x0,d8x1]
          ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,ie,high.eq,high.w5,d0x1,d3x0,d5x0,d8x0,d8x1]
          ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,cm,ie,high.eq,high.w5,d0x1,d3x0,d5x0,d8x1]
       ·rcases step53 k (341) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.bi,h.so,ya,cm,hg,ie,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,lm,high.w5,d0x2,d6x0,d7x0]
        ·rcases step53 p (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,cm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases h.bucket hg with d9x0|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩
           ·linarith only[h.q.hv.1,ie,high.eq,high.w5,d0x0,d0x2,d1x1,d4x0,d5x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hv.1,h.so,ya,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0,d7x0,d9x0,d9x1]
           ·linarith only[h.q.hv.1,h.so,ya,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0,d7x0,d9x0,d9x1]
           ·linarith only[h.q.hv.1,h.so,ya,cm,ie,high.eq,high.w5,d0x0,d1x1,d3x0,d4x0,d5x0,d7x0,d9x1]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hi,h.bi,h.so,uv,ay,cm,hg,high.eq,d0x0,d1x1,d4x0,d5x0,d6x0,d8x0]
          ·rcases h.bucket hg with d9x0|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩
           ·linarith only[h.q.hc,h.bi,uv,ie,high.eq,high.w5,d0x0,d1x1,d2x0,d3x0,d4x0,d5x0,d8x0,d9x0]
           ·linarith only[h.q.hv.1,h.bi,h.so,ya,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0,d9x0,d9x1]
           ·linarith only[h.q.hv.1,h.bi,h.so,ya,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0,d9x0,d9x1]
           ·linarith only[h.q.hv.1,h.bi,h.so,ya,cm,ie,high.eq,high.w5,d0x0,d1x1,d3x0,d4x0,d5x0,d9x1]
      ·rcases step53 k (341) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d0x2,d6x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.w5,d0x2,d5x0,d6x0,d7x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ya,cm,hg,ie,high.eq,d3x0,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,lm,high.w5,d0x2,d5x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.1,h.bi,h.so,h.pay.floor,uv,ay,cm,hg,ie,high.eq,d0x0,d1x1,d5x0,d6x0]
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ie,high.eq,high.w5,d0x0,d1x1,d2x0,d3x0,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ya,ie,high.eq,high.w5,d3x0,d4x0,d7x0,d7x1]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ya,ie,high.eq,high.w5,d3x0,d4x0,d7x0,d7x1]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ya,cm,ie,high.eq,high.w5,d3x0,d4x0,d7x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
