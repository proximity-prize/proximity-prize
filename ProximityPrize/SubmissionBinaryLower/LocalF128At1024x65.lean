import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section UnitAffineLocal8x68
section
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashE128x68pef07a3e363:EvenRules53 128 ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[d0x0,h.so,erz,yn,h.q.hi,h.q.hc,h.pay.pos,h.q.hv.1,un,d1x0,az,h.bi,ay]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[d0x0,ezr,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,h.q.hr,un,h.bi,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[ez,d2x0,h.so,erz,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,kz,d3x0,d1x1,ay]
     ·linarith only[h.so,erz,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d3x0,d1x1,h.q.he.2,ay]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[d0x0,d1x1,erz,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,az,d2x0,h.bi,ay]
    ·linarith only[d0x0,h.so,d1x1,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d2x0,ya,h.q.he.2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[d0x0,d1x1,erz,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,az,d2x0,h.bi,ay]
    ·linarith only[d0x0,h.so,erz,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d2x0,h.bi,h.q.he.2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[ez,d1x1,erz,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,az,d2x0,h.bi,h.q.he.2,ay]
    ·linarith only[h.so,d1x1,erz,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d2x0,ya,h.bi,h.q.he.2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[d0x0,d1x1,erz,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,az,d1x3,d2x0,h.bi,ay]
    ·linarith only[d0x0,h.so,d1x1,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d2x0,ya,h.q.he.2]
   ·linarith only[d0x0,ez,h.so,d1x1,erz,h.pay.pole.1,h.q.hc,h.q.hv.1,un,d1x3,h.bi,h.q.he.2,ay]
  ·linarith only[h.pay.floor,h.so,h.q.hv.2,erz,h.pay.pole.1,h.q.hc,h.q.hv.1,un,h.q.he.1,d0x0,az,h.bi,ay]
  ·linarith only[h.so,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,un,d0x0,kz,h.q.hK,h.bi,h.q.he.2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.so,ie,yn,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hr,un,h.q.he.1,hg,hw]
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
    ·exfalso;linarith only[high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d0x0,d2x0,h.q.he.2]
    ·exfalso;linarith only[high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,d0x0,d1x0]
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·linarith only[d1x0,h.so,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,h.q.hv.1,un,hg,d0x0,cm,d2x0]
    ·rcases step53 w (154) with d3x0|d3x0
     ·linarith only[high.eq,h.so,ie,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,un,h.q.he.1,hg,d2x0,cm,d3x0,ay]
     ·rcases step53 k (77) with d4x0|d4x0
      ·linarith only[high.eq,d3x0,h.so,ie,h.b0,h.pay.pole.1,h.pay.pos,h.q.hv.1,un,hg,d2x0,cm,d4x0,ay]
      ·linarith only[high.eq,d3x0,d4x0,h.so,ie,h.q.hi,h.pay.pole.1,h.pay.pos,un,hg,d0x0,cm,h.bi,ay]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·exfalso;linarith only[d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (42) with d7x0|d7x0
         ·rcases step53 p (146) with d8x0|d8x0
          ·exfalso;linarith only[d1x0,high.eq,lm,ie,h.q.hv.1,un,h.q.he.1,d0x0,d3x1,d6x0,d7x0,d8x0]
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith only[d1x0,high.eq,lm,ie,h.q.hc,h.q.hv.1,un,d0x0,d3x1,d7x0,d5x0,h.bi,d9x0,ay]
           ·linarith only[d1x0,high.eq,lm,d9x0,h.q.hi,h.q.hc,un,h.q.he.1,d3x1,d7x0,d6x0,h.bi,d4x0,ay]
         ·rcases step53 k (106) with d8x0|d8x0
          ·linarith only[d1x0,high.eq,lm,h.pay.floor,ie,h.q.hc,h.q.hv.1,un,d0x0,d3x1,d5x0,h.bi,d8x0,ay]
          ·rcases step53 T (173) with d9x0|d9x0
           ·rcases step53 w (171) with d10x0|d10x0
            ·linarith only[d1x0,high.eq,lm,d8x0,yn,h.q.hi,h.q.hc,un,h.q.he.1,d3x1,h.bi,d9x0,d4x0,d10x0]
            ·linarith only[d1x0,high.eq,lm,d8x0,d10x0,h.q.hc,un,high.w5,d3x1,d6x0,h.bi,d9x0,d4x0,ay]
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·linarith only[d1x0,high.eq,lm,d8x0,d9x0,av,h.q.hi,h.q.hc,d3x1,d10x0,d6x0,h.bi,d4x0,ay]
            ·linarith only[d1x0,high.eq,lm,h.pay.floor,d8x0,h.q.hi,h.q.hc,un,h.q.he.1,d10x0,d6x0,h.bi,d4x0,ay]
        ·linarith only[d1x0,high.eq,h.pay.floor,h.q.hi,h.q.hc,un,h.q.he.1,d0x0,d6x0,d3x1,d5x0,h.bi,d4x0,ay]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith only[d1x0,lm,h.pay.floor,ie,h.q.hc,un,d0x0,d5x0,high.w5,d3x1,d6x0,ya,h.bi,d4x0]
        ·rcases step53 T (168) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·exfalso;linarith only[d1x0,h.q.hv.2,ie,h.q.hv.1,d0x0,d6x0,high.w5,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (44) with d9x0|d9x0
           ·rcases step53 w (173) with d10x0|d10x0
            ·linarith only[d1x0,high.eq,d8x0,h.q.hi,h.q.hc,un,h.q.he.1,d5x0,d6x0,d3x1,h.bi,d7x0,d4x0,d10x0]
            ·linarith only[d1x0,high.eq,d8x0,d10x0,ie,h.q.hc,un,high.w5,d3x1,d9x0,h.bi,d7x0,d4x0,ay]
           ·linarith only[d1x0,high.eq,h.q.hi,h.q.hc,un,h.q.he.1,d0x0,d9x0,high.w5,d3x1,h.bi,d7x0,d4x0,ay]
         ·rcases splitGap53 h.modT (by decide) (42) with d8x0|d8x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·exfalso;linarith only[d7x0,d8x0,d9x0]
           ·rcases step53 k (106) with d10x0|d10x0
            ·exfalso;linarith only[d1x0,h.q.hv.2,ie,h.q.hv.1,d0x0,d6x0,high.w5,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·linarith only[d1x0,high.eq,d10x0,h.q.hi,h.q.hc,h.q.he.1,d9x0,high.w5,d3x1,d8x0,d11x0,h.bi,d4x0,ay]
             ·linarith only[d1x0,high.eq,h.q.hi,h.q.hc,h.q.he.1,d9x0,d0x0,d11x0,high.w5,d3x1,d8x0,h.bi,d4x0,ay]
          ·rcases step53 p (132) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith only[d1x0,high.eq,h.pay.floor,ie,h.q.hc,h.q.hv.1,un,d0x0,d5x0,d6x0,d3x1,h.bi,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·exfalso;linarith only[d10x0,d11x0,ay]
             ·rcases step53 r (88) with d12x0|d12x0
              ·exfalso;linarith only[high.eq,d10x0,ie,h.q.hv.1,hg,d6x0,high.w5,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·linarith only[d1x0,high.eq,h.pay.floor,d12x0,ie,h.q.hc,un,d0x0,high.w5,d3x1,d13x0,h.bi,d4x0,ay]
               ·linarith only[d1x0,high.eq,h.pay.floor,ie,h.q.hc,h.q.hv.1,un,d0x0,d13x0,d8x0,high.w5,h.bi,d9x0,ay]
           ·rcases step53 k (106) with d10x0|d10x0
            ·exfalso;linarith only[d1x0,h.q.hv.2,ie,h.q.hv.1,d0x0,d6x0,high.w5,d10x0]
            ·rcases step53 p (134) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith only[d1x0,high.eq,h.pay.floor,ie,h.q.hc,h.q.hv.1,un,d0x0,d5x0,d6x0,d3x1,h.bi,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·exfalso;linarith only[d12x0,d13x0,ay]
               ·rcases step53 w (173) with d14x0|d14x0
                ·linarith only[high.eq,h.pay.floor,d12x0,ie,h.q.hc,un,hg,d0x0,d13x0,d3x1,h.bi,d11x0,d4x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (44) with d15x0|d15x0
                 ·linarith only[d1x0,high.eq,d10x0,d9x0,d14x0,ie,h.q.hc,un,d13x0,high.w5,d3x1,d15x0,h.bi,d4x0]
                 ·linarith only[d1x0,high.eq,h.pay.floor,ie,h.q.hc,un,h.q.he.1,d0x0,d15x0,d8x0,high.w5,h.bi,d4x0,ay]
             ·rcases step53 w (173) with d12x0|d12x0
              ·linarith only[d10x0,d11x0,h.q.hi,h.q.hc,un,h.q.he.1,hg,d5x0,d6x0,d8x0,h.bi,d4x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·linarith only[d1x0,high.eq,d10x0,d11x0,d12x0,ie,h.q.hc,un,high.w5,d3x1,d13x0,h.bi,d4x0,ay]
               ·linarith only[d1x0,high.eq,d11x0,h.q.hi,h.q.hc,un,h.q.he.1,d0x0,d13x0,d8x0,high.w5,h.bi,d4x0,ay]
      ·exfalso;linarith only[d2x0,d4x4]
    ·linarith only[d1x0,high.eq,ie,d2x1,yn,h.q.hi,h.pay.pole.1,h.q.hc,un,d0x0,d2x3,h.bi,high.w2,ay]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exfalso;linarith only[d4x0,d2x0]
      ·linarith only[d1x0,high.eq,lm,yn,h.q.hi,h.pay.pole.1,h.q.hc,un,d2x1,d0x0,d2x3,h.bi,d3x0,d4x0]
      ·linarith only[d1x0,high.eq,h.q.hi,h.pay.pole.1,h.q.hc,un,d2x1,d4x1,d0x0,d4x2,d4x3,h.bi,d3x0,ay]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with d5x0|d5x0
       ·rcases step53 k (110) with d6x0|d6x0
        ·rcases step53 a (31) with d7x0|d7x0
         ·rcases step53 r (102) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (50) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d11x0|d11x0
             ·rcases step53 k (109) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (48) with d13x0|d13x0
               ·rcases step53 a (20) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (47) with d16x0|d16x0
                  ·rcases step53 k (108) with d17x0|d17x0
                   ·rcases step53 a (13) with d18x0|d18x0
                    ·rcases step53 r (92) with d19x0|d19x0
                     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d20x0|d20x0
                      ·rcases splitGap53 h.q.hp (by decide) (45) with d21x0|d21x0
                       ·linarith only[d1x0,high.eq,h.q.hi,h.pay.pole.1,h.q.hc,un,d2x1,d0x0,high.w5,d4x3,d21x0,h.bi,d3x0,ay]
                       ·exfalso;linarith only[high.eq,d1x0,h.q.hi,d2x1,d0x0,d21x0,d20x0,d3x0,d17x0,ay]
                      ·rcases step53 p (311) with d21x0|d21x0
                       ·rcases splitGap53 h.q.hp (by decide) (45) with d22x0|d22x0
                        ·exfalso;linarith only[high.eq,hg,d2x1,d20x0,high.w5,d22x0,ya,d3x0,h.q.he.2]
                        ·exfalso;linarith only[h.q.hi,d2x1,d22x0,d3x0,d19x0]
                       ·rcases splitGap53 h.q.hp (by decide) (45) with d22x0|d22x0
                        ·exfalso;linarith only[high.eq,hg,d2x1,d20x0,high.w5,d22x0,ya,d3x0,h.q.he.2]
                        ·exfalso;linarith only[h.q.hi,d2x1,d22x0,d3x0,d19x0]
                     ·exfalso;linarith only[high.eq,d1x0,d19x0,d0x0,d17x0,d18x0]
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d19x0|d19x0
                     ·exfalso;linarith only[d18x0,d19x0,ay]
                     ·rcases step53 r (93) with d20x0|d20x0
                      ·rcases step53 e (0) with d21x0|d21x0
                       ·exfalso;linarith only[h.q.hi,d2x1,d3x0,d21x0]
                       ·rcases step53 b (0) with d22x0|d22x0
                        ·linarith only[d1x0,high.eq,d21x0,h.pay.pole.1,h.q.hc,un,d2x1,d0x0,d19x0,high.w5,d4x3,d22x0,d3x0,d20x0]
                        ·exfalso;linarith only[d22x0,d2x1,h.bi,d3x0,h.q.he.2]
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d21x0|d21x0
                       ·exfalso;linarith only[high.eq,d1x0,d20x0,d0x0,d21x0,d17x0,ay]
                       ·rcases step53 r (94) with d22x0|d22x0
                        ·rcases splitGap53 h.q.hp (by decide) (46) with d23x0|d23x0
                         ·exfalso;linarith only[d20x0,d23x0,h.q.he.2]
                         ·exfalso;linarith only[h.q.hi,d2x1,d23x0,d3x0,d22x0]
                        ·exfalso;linarith only[d1x0,d22x0,d2x1,d0x0,high.w5,d3x0,d17x0,h.q.he.2]
                   ·linarith only[d1x0,high.eq,d17x0,h.q.hi,h.pay.pole.1,h.q.hc,un,d2x1,high.w5,d4x3,d16x0,h.bi,d3x0,ay]
                  ·exfalso;linarith only[high.eq,d1x0,h.q.hi,d2x1,d0x0,d16x0,d15x0,d3x0,d12x0,ay]
                 ·rcases step53 r (96) with d16x0|d16x0
                  ·exfalso;linarith only[high.eq,hg,d2x1,d15x0,high.w5,ya,d3x0,d16x0,h.q.he.2]
                  ·exfalso;linarith only[high.eq,d1x0,d16x0,d0x0,d12x0,d14x0]
                ·rcases step53 k (108) with d15x0|d15x0
                 ·exfalso;linarith only[high.eq,d1x0,d14x0,d2x1,d0x0,high.w5,d3x0,d15x0,h.q.he.2]
                 ·rcases step53 p (244) with d16x0|d16x0
                  ·linarith only[d1x0,high.eq,d15x0,h.pay.pole.1,h.q.hc,un,high.w5,d4x3,d13x0,h.bi,d16x0,d3x0,h.q.he.2,ay]
                  ·linarith only[high.eq,d15x0,d14x0,d16x0,h.q.hi,h.pay.pole.1,h.q.hc,un,hg,high.w5,d13x0,h.bi,d3x0,ay]
               ·rcases step53 p (208) with d14x0|d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·exfalso;linarith only[high.eq,d1x0,d2x1,d0x0,high.w5,d4x3,d16x0,d3x0,d12x0,d14x0]
                  ·exfalso;linarith only[d16x0,d2x1,d3x0,h.q.he.2]
                 ·exfalso;linarith only[d15x0,d2x1,h.bi,d3x0,h.q.he.2]
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·exfalso;linarith only[d1x0,d2x1,d0x0,d13x0,high.w5,d16x0,d3x0,d12x0]
                  ·exfalso;linarith only[d16x0,d2x1,d3x0,h.q.he.2]
                 ·exfalso;linarith only[d15x0,d2x1,h.bi,d3x0,h.q.he.2]
              ·rcases step53 e (0) with d13x0|d13x0
               ·exfalso;linarith only[h.q.hi,d2x1,d3x0,d13x0]
               ·linarith only[d1x0,high.eq,d13x0,d12x0,h.q.hi,h.pay.pole.1,h.q.hc,un,high.w5,d4x3,d11x0,h.bi,d3x0,ay]
             ·rcases step53 k (109) with d12x0|d12x0
              ·exfalso;linarith only[high.eq,d1x0,d2x1,d0x0,d11x0,high.w5,ya,d3x0,d12x0,h.q.he.2]
              ·rcases step53 w (183) with d13x0|d13x0
               ·linarith only[high.eq,d12x0,h.q.hi,h.pay.pole.1,h.q.hc,un,hg,d11x0,d4x3,d10x0,ya,h.bi,d3x0,d13x0]
               ·exfalso;linarith only[d1x0,d13x0,d2x1,high.w5,d10x0,d3x0,h.q.he.2]
            ·exfalso;linarith only[high.eq,d1x0,h.q.hi,d2x1,d0x0,d10x0,d9x0,d3x0,d6x0,ay]
           ·rcases step53 p (181) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (50) with d11x0|d11x0
             ·exfalso;linarith only[high.eq,hg,d2x1,d9x0,high.w5,d11x0,ya,d3x0,h.q.he.2]
             ·exfalso;linarith only[h.q.hi,d2x1,d11x0,d3x0,d8x0]
            ·rcases splitGap53 h.q.hp (by decide) (50) with d11x0|d11x0
             ·exfalso;linarith only[high.eq,hg,d2x1,d9x0,high.w5,d11x0,ya,d3x0,h.q.he.2]
             ·exfalso;linarith only[h.q.hi,d2x1,d11x0,d3x0,d8x0]
          ·exfalso;linarith only[high.eq,d1x0,d8x0,d0x0,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with d8x0|d8x0
          ·exfalso;linarith only[d7x0,d8x0,ay]
          ·rcases step53 r (103) with d9x0|d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hi,d2x1,d3x0,d10x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·exfalso;linarith only[high.eq,d1x0,d10x0,d7x0,d0x0,high.w5,d12x0,d6x0]
              ·exfalso;linarith only[d12x0,d2x1,d3x0,h.q.he.2]
             ·exfalso;linarith only[d11x0,d2x1,h.bi,d3x0,h.q.he.2]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with d10x0|d10x0
            ·exfalso;linarith only[high.eq,d1x0,d9x0,d0x0,d10x0,d6x0,ay]
            ·rcases step53 r (104) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (51) with d12x0|d12x0
              ·exfalso;linarith only[d9x0,d12x0,h.q.he.2]
              ·exfalso;linarith only[h.q.hi,d2x1,d12x0,d3x0,d11x0]
             ·exfalso;linarith only[high.eq,d1x0,d11x0,d0x0,d5x0,d6x0,ay]
        ·rcases step53 e (0) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hi,d2x1,d3x0,d7x0]
         ·rcases step53 p (152) with d8x0|d8x0
          ·linarith only[d1x0,high.eq,d6x0,h.pay.pole.1,h.q.hc,un,high.w5,d4x3,d5x0,h.bi,d8x0,d3x0,h.q.he.2,ay]
          ·rcases step53 r (104) with d9x0|d9x0
           ·linarith only[d1x0,high.eq,d7x0,d6x0,h.q.hi,h.pay.pole.1,h.q.hc,un,high.w5,d4x3,h.bi,d3x0,d9x0,ay]
           ·linarith only[d1x0,high.eq,d7x0,d9x0,d6x0,h.q.hi,h.pay.pole.1,h.q.hc,un,d4x3,d5x0,h.bi,d3x0,ay]
       ·rcases step53 k (110) with d6x0|d6x0
        ·exfalso;linarith only[high.eq,d1x0,d2x1,d0x0,d5x0,high.w5,ya,d3x0,d6x0,h.q.he.2]
        ·rcases splitGap53 h.q.hp (by decide) (52) with d7x0|d7x0
         ·exfalso;linarith only[high.eq,hg,d2x1,d5x0,high.w5,d7x0,ya,d3x0,h.q.he.2]
         ·rcases step53 a (38) with d8x0|d8x0
          ·linarith only[d1x0,high.eq,h.pay.floor,h.q.hi,h.pay.pole.1,h.q.hc,un,d2x1,d0x0,d7x0,h.bi,d3x0,ay,d8x0]
          ·rcases step53 p (141) with d9x0|d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hi,d2x1,d3x0,d10x0]
            ·linarith only[d1x0,high.eq,h.pay.floor,d10x0,d6x0,h.pay.pole.1,h.q.hc,un,d7x0,high.w5,h.bi,d9x0,d3x0,ay]
           ·rcases step53 e (0) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hi,d2x1,d3x0,d10x0]
            ·linarith only[d1x0,d10x0,d6x0,d9x0,d8x0,h.q.hi,h.pay.pole.1,h.q.hc,un,d7x0,high.w5,h.bi,d3x0,ay]
     ·exfalso;linarith only[d3x0,d3x1,h.q.hi,d2x2,h.q.he.2,high.w2]
    ·linarith only[d1x0,high.eq,lm,ie,h.q.hi,h.pay.pole.1,h.q.hc,un,h.q.he.1,d0x0,high.w5,d2x3,h.bi,ay]
    ·linarith only[d1x0,high.eq,lm,ie,h.q.hi,h.pay.pole.1,h.q.hc,un,h.q.he.1,d0x0,high.w5,d2x3,h.bi,ay]
   ·linarith only[d1x1,d1x0,high.eq,lm,h.so,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,h.q.hv.1,un,h.q.he.1,high.w2]
   ·linarith only[d1x0,high.eq,lm,h.so,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,h.q.hv.1,un,h.q.he.1,d1x1,high.w2]
   ·linarith only[high.eq,lm,h.so,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,h.q.hv.1,un,h.q.he.1,d1x1,cm,high.w2]
theorem cashE1024x68p5721477724:EvenRules53 1024 ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[d0x0,ezr,ez,h.so,erz,yn,h.q.hc,h.pay.pos,h.q.hv.1,d1x0,az,h.bi,ay]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[ez,h.so,erz,yn,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,h.q.hr,kz,ut,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (0) with d4x0|d4x0
      ·linarith only[d0x0,d2x0,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,ut,h.bi,d3x0,d4x0,re]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[d0x0,ez,d4x0,erz,h.pay.pole.1,h.q.hc,h.pay.pos,ut,d5x0,h.bi,d3x0,d1x1,ay]
       ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
        ·linarith only[d0x0,ez,d4x0,erz,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,d5x0,ut,d6x0,h.bi]
        ·linarith only[d0x0,ez,h.so,erz,h.pay.pole.1,h.q.hc,h.pay.pos,d6x0,ut,h.bi,d3x0,d1x1,ay]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[d0x0,d3x0,ve,d3x1,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,vr,h.bi,d1x1,d3x5]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,ut,d2x0,ay]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[d0x0,d1x1,d1x2,d4x0,h.q.he.2]
      ·linarith only[d0x0,d2x0,h.so,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,d4x0,ut,az,d3x0,h.q.he.2,ay]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[d3x0,ve,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,vr,kz,h.bi,d3x5,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,ut,d2x0,ay]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[d0x0,d1x1,d1x2,d4x0,h.q.he.2]
      ·linarith only[d0x0,h.so,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,d4x0,ut,az,d3x0,h.q.he.2,ay]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[d3x0,ve,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,vr,kz,h.bi,d3x5,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,ut,d2x0,ay]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[d0x0,d1x1,d1x2,d4x0,h.q.he.2]
      ·linarith only[d0x0,d2x0,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,d4x0,ut,az,h.bi,d3x0,h.q.he.2,ay]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[d3x0,ve,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,vr,kz,h.bi,d3x5,vw]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,ut,d2x0,ay]
    ·linarith only[d0x0,ez,d2x0,h.so,d1x1,erz,h.pay.pole.1,h.q.hc,h.pay.pos,ut,d1x3,h.bi,ay]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,ut,d2x0,ay]
    ·linarith only[d0x0,ez,d2x0,h.so,d1x1,erz,h.b0,h.pay.pole.1,h.q.hc,ut,d1x3,h.q.he.2,ay]
  ·linarith only[h.pay.floor,ez,h.so,erz,h.pay.pole.1,h.q.hc,h.q.he.1,d0x0,ut,az,h.bi,hz.hw,ay]
  ·linarith only[ez,h.so,kwz,yn,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,d0x0,uk,h.q.he.2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.so,ie,yn,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hr,h.q.he.1,hg,ur,d1x0,hw]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[d1x0,h.so,ie,yn,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,d1x2,hg,d2x0,d1x5]
    ·exfalso;linarith only[d1x0,h.q.hv.2,d2x0,d0x0,hw]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.pay.floor,d0x0,ie,av,yn,h.q.hi,h.pay.pole.1,h.q.hc,un,hg,d2x0,d1x0,h.bi,h.q.he.2]
    ·linarith only[h.pay.floor,ie,av,yn,h.q.hi,h.q.hc,un,hg,d2x0,rb,d1x0,h.bi,h.q.he.2,hw]
   ·rcases step53 k (3) with d2x0|d2x0
    ·linarith only[h.so,ie,yn,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,hg,d1x0,ut,d2x0,hw]
    ·linarith only[d2x0,h.so,ie,av,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,hg,h.bi,h.q.he.2,hw,ay]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (341) with d0x0|d0x0
  ·rcases step53 r (682) with d1x0|d1x0
   ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,h.q.ha,hg,d1x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d4x0,d0x0,h.q.he.2]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exfalso;linarith only[d5x0,d6x0]
        ·linarith only[d3x0,high.eq,lm,h.pay.floor,d1x0,h.q.hv.2,h.q.hc,un,d4x0,d6x1,d0x0,h.bi,d2x0,ay]
       ·linarith only[d3x0,high.eq,d1x0,d5x1,yn,h.pay.pole.1,h.q.hc,d4x0,ut,d5x2,d5x3,d0x0,h.bi,d2x0]
       ·linarith only[d3x0,high.eq,lm,yn,h.pay.pole.1,h.q.hc,d5x1,d4x0,ut,d5x3,d0x0,h.bi,d2x0,h.q.he.2]
       ·exfalso;linarith only[high.eq,lm,h.q.hv.2,ie,h.q.hv.1,hg,d5x1,d0x0]
       ·exfalso;linarith only[high.eq,lm,h.q.hv.2,ie,h.q.hv.1,hg,d5x1,d0x0]
     ·exfalso;linarith only[d3x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d0x0,h.q.he.2]
     ·exfalso;linarith only[d3x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d0x0,h.q.he.2]
     ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,d3x0,d0x0,h.q.he.2]
    ·exfalso;linarith only[d2x0,high.eq,d2x1,h.q.hv.2,hg,d0x0,h.q.he.2,high.w2]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (409) with d4x0|d4x0
      ·rcases step53 k (613) with d5x0|d5x0
       ·linarith only[high.eq,h.so,h.q.hv.2,ie,yn,h.b0,h.q.hc,h.pay.pos,h.q.hv.1,un,h.q.ha,hg,ut,d5x0]
       ·linarith only[high.eq,d5x0,la,yn,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.ha,hg,d3x0,ut,d4x0,d1x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·exfalso;linarith only[d5x0,d7x0,d6x0]
         ·rcases step53 k (614) with d8x0|d8x0
          ·linarith only[h.so,ie,yn,h.b0,h.q.hc,h.pay.pos,h.q.hv.1,un,h.q.he.1,hg,d4x0,d7x0,d8x0]
          ·linarith only[d2x0,high.eq,d8x0,yn,h.q.hi,h.q.hc,h.pay.pos,un,h.q.he.1,d3x0,d7x0,h.bi,d1x0,ay]
        ·linarith only[high.eq,h.so,ie,h.b0,h.q.hc,h.pay.pos,h.q.he.1,hg,d5x0,d6x2,d3x0,d1x0,um,ay]
       ·rcases step53 k (614) with d6x0|d6x0
        ·linarith only[h.so,ie,yn,h.b0,h.q.hc,h.pay.pos,h.q.hv.1,un,h.q.he.1,hg,d4x0,ut,d6x0]
        ·linarith only[d2x0,high.eq,d6x0,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.he.1,d3x0,ut,h.bi,d1x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exfalso;linarith only[d5x1,d6x0,ay]
        ·rcases step53 r (820) with d7x0|d7x0
         ·exfalso;linarith only[high.eq,h.so,ie,h.b0,h.q.hv.1,hg,d5x1,d4x0,d3x0,d7x0]
         ·linarith only[d7x0,h.so,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.he.1,hg,d6x0,d3x0,ut,d1x0]
       ·linarith only[high.eq,h.pay.floor,h.so,h.q.hv.2,h.b0,h.pay.pole.1,h.q.hc,h.q.hv.1,hg,d3x0,ut,d5x2,h.q.he.2,ay]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exfalso;linarith only[d4x0,d5x0]
       ·linarith only[d2x0,high.eq,lm,h.pay.floor,ie,h.q.hc,un,h.q.he.1,d3x0,high.w5,d5x1,h.bi,d1x0,ay]
      ·linarith only[d2x0,high.eq,d4x1,h.q.hi,h.pay.pole.1,h.q.hc,h.q.he.1,d3x0,d0x0,ut,d4x3,h.bi,d1x0,ay]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d4x0]
       ·exfalso;linarith only[high.eq,d2x0,h.q.hi,d4x1,d0x0,d4x2,d1x0,d5x0]
       ·linarith only[d2x0,high.eq,h.q.hi,h.pay.pole.1,h.q.hc,d4x1,d3x0,d0x0,ut,d5x2,d5x3,h.bi,d1x0,ay]
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[d2x0,high.eq,h.q.hi,h.pay.pole.1,h.q.hc,d4x1,d3x0,d0x0,ut,d5x3,d8x0,d6x0,d1x0,ay]
          ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
           ·rcases step53 k (853) with d10x0|d10x0
            ·exfalso;linarith only[d2x0,lm,d4x1,d3x0,d8x0,high.w5,ya,d7x0,d1x0,d10x0]
            ·linarith only[d2x0,high.eq,d10x0,h.pay.pole.1,h.q.hc,d8x0,ut,high.w5,d5x3,d9x0,ya,d7x0,d6x0,d1x0]
           ·rcases step53 r (686) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hi,d4x1,d9x0,d1x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·linarith only[d2x0,high.eq,d10x0,h.q.hi,h.pay.pole.1,h.q.hc,d4x1,d3x0,ut,d5x3,d11x0,d6x0,d1x0,ay]
             ·rcases splitGap53 h.q.hp (by decide) (343) with d12x0|d12x0
              ·exfalso;linarith only[high.eq,hg,d11x0,high.w5,d12x0,ya,d7x0,h.q.he.2]
              ·rcases step53 k (854) with d13x0|d13x0
               ·exfalso;linarith only[d2x0,d4x1,d3x0,d12x0,high.w5,d7x0,d1x0,d13x0]
               ·rcases splitGap53 h.q.hp (by decide) (345) with d14x0|d14x0
                ·rcases step53 a (14) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d16x0|d16x0
                  ·linarith only[d2x0,high.eq,d13x0,h.q.hi,h.pay.pole.1,h.q.hc,d4x1,ut,high.w5,d5x3,d16x0,d6x0,d1x0,ay]
                  ·rcases step53 w (1371) with d17x0|d17x0
                   ·linarith only[high.eq,h.q.hi,h.pay.pole.1,h.q.hc,hg,d3x0,d16x0,ut,d5x3,d14x0,ya,d6x0,d1x0,d17x0]
                   ·exfalso;linarith only[high.eq,d2x0,d17x0,d4x1,high.w5,d7x0,d1x0,d15x0]
                 ·linarith only[d2x0,high.eq,d15x0,d13x0,h.pay.pole.1,h.q.hc,ut,high.w5,d5x3,d14x0,d7x0,d6x0,d1x0,ay]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d15x0|d15x0
                 ·linarith only[d2x0,high.eq,h.q.hi,h.pay.pole.1,h.q.hc,d4x1,d3x0,d14x0,ut,d5x3,d15x0,d6x0,d1x0,ay]
                 ·rcases step53 p (3248) with d16x0|d16x0
                  ·rcases step53 e (0) with d17x0|d17x0
                   ·exfalso;linarith only[h.q.hi,d4x1,d1x0,d17x0]
                   ·linarith only[d2x0,high.eq,d17x0,h.pay.pole.1,h.q.hc,d3x0,d15x0,ut,high.w5,d5x3,d7x0,d6x0,d1x0,ay]
                  ·rcases step53 e (0) with d17x0|d17x0
                   ·exfalso;linarith only[h.q.hi,d4x1,d1x0,d17x0]
                   ·linarith only[d2x0,d17x0,d16x0,h.q.hi,h.pay.pole.1,h.q.hc,d3x0,d14x0,d15x0,ut,high.w5,d6x0,d1x0]
         ·exfalso;linarith only[d7x0,d4x1,d1x0,h.q.he.2]
        ·exfalso;linarith only[d6x0,d4x1,h.bi,d1x0,h.q.he.2]
      ·linarith only[d2x0,high.eq,lm,ie,h.pay.pole.1,h.q.hc,h.q.he.1,d3x0,ut,high.w5,d4x3,h.bi,d1x0,ay]
      ·linarith only[d2x0,high.eq,lm,ie,h.pay.pole.1,h.q.hc,h.q.he.1,d3x0,ut,high.w5,d4x3,h.bi,d1x0,ay]
    ·linarith only[d2x1,d2x0,high.eq,lm,h.so,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,h.q.he.1,ut,d1x0,high.w2]
    ·linarith only[d2x0,high.eq,lm,h.so,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,h.q.he.1,d2x1,ut,d1x0,high.w2]
    ·linarith only[high.eq,lm,h.so,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,h.q.he.1,ut,d2x1,cm,d1x0,high.w2]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases step53 w (1228) with d4x0|d4x0
      ·linarith only[d1x0,high.eq,d1x1,h.so,ie,yn,h.q.hi,h.b0,h.pay.pole.1,h.q.hc,h.pay.pos,hg,d1x5,d4x0]
      ·exfalso;linarith only[high.eq,d1x1,d2x0,d4x0,d1x3,d3x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d4x0,d1x4]
      ·linarith only[d2x0,d1x0,high.eq,d1x1,ie,yn,h.q.hi,h.pay.pole.1,h.q.hc,d3x0,d0x0,d4x3,h.bi,d1x5]
      ·exfalso;linarith only[d1x0,high.eq,d1x1,d2x0,h.q.hi,d0x0,d4x2,high.w2]
      ·exfalso;linarith only[d1x0,d1x1,ie,d4x1,high.w2]
      ·exfalso;linarith only[d1x0,d1x1,ie,d4x1,high.w2]
    ·linarith only[d2x1,d2x0,d1x0,high.eq,d1x1,h.so,ie,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,d1x5,high.w2]
    ·linarith only[d2x0,d1x0,high.eq,d1x1,h.so,ie,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,d2x1,d1x5,high.w2]
    ·linarith only[d1x0,high.eq,d1x1,h.so,ie,yn,h.q.hi,h.b0,h.pay.pole.1,h.pay.pos,d2x1,cm,d1x5,high.w2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

end UnitAffineLocal8x68

section UnitLocalP64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At2048x65_0 {P:ℤ} (hp0:2048≤P):Rules53 .p P ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,hmin,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,hmin,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 p (10139) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,hmin,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,z0x0,z0x1,d1x0,d1x3,d2x0,d4x0]
      ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,hmin,ez,ezr,erz,az,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,rb,hmin,ez,ezr,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hmin,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,ef,her,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·rcases step53 r (2049) with d2x0|d2x0
     ·linarith only[hmin,hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (1024) with d3x0|d3x0
      ·linarith only[h.q.he.2,d2x0,d3x0]
      ·rcases splitMultiple53 hwke (by decide) (1537) with d4x0|d4x0
       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (1025) with d5x0|d5x0
        ·linarith only[her,z0x0,d4x0,d5x0]
        ·rcases splitMultiple53 h4 (by decide) (256) with d6x0|d6x0
         ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (128) with d7x0|d7x0
          ·linarith only[z0x0,d6x0,d7x0]
          ·rcases step53 r (2065) with d8x0|d8x0
           ·linarith only[hg,z0x0,d0x0,d1x1,d1x3,d7x0,d8x0]
           ·rcases splitGap53 h.q.hp (by decide) (1032) with d9x0|d9x0
            ·linarith only[h.q.he.2,d8x0,d9x0]
            ·rcases splitMultiple53 hwke (by decide) (1549) with d10x0|d10x0
             ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d9x0,d10x0]
             ·rcases splitGap53 h.q.hp (by decide) (1033) with d11x0|d11x0
              ·linarith only[her,z0x0,d10x0,d11x0]
              ·rcases splitMultiple53 h4 (by decide) (258) with d12x0|d12x0
               ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d11x0,d12x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d12x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,hk,hs,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,lmu,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hmin,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hmin,hs,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 T (1519) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d2x0]
       ·rcases splitMultiple53 h4 (by decide) (896) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x0,d2x0,d3x0]
        ·rcases splitMultiple53 hkpe (by decide) (555) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d3x0,d4x0]
         ·rcases splitMultiple53 hgap (by decide) (342) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d5x0]
          ·rcases splitMultiple53 hkpe (by decide) (556) with d6x0|d6x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (684) with d7x0|d7x0
            ·linarith only[h.q.he.2,hg,high.eq,eq7,d5x0,d6x0,d7x0]
            ·rcases splitMultiple53 hgap (by decide) (343) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d7x0,d8x0]
             ·rcases splitMultiple53 hwke (by decide) (2488) with d9x0|d9x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d8x0,d9x0]
              ·rcases splitMultiple53 hkpe (by decide) (558) with d10x0|d10x0
               ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d8x0,d9x0,d10x0]
               ·rcases splitMultiple53 hrp (by decide) (-345) with d11x0|d11x0
                ·rcases step53 k (2237) with d12x0|d12x0
                 ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d13x0|d13x0
                  ·linarith only[h.q.he.2,h.q.ha,high.eq,eq7,d11x0,d12x0,d13x0]
                  ·rcases splitMultiple53 hgap (by decide) (347) with d14x0|d14x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d13x0,d14x0]
                   ·rcases splitMultiple53 hwke (by decide) (2517) with d15x0|d15x0
                    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d14x0,d15x0]
                    ·rcases splitGap53 h.modT (by decide) (386) with d16x0|d16x0
                     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d14x0,d15x0,d16x0]
                     ·rcases splitMultiple53 hkpe (by decide) (565) with d17x0|d17x0
                      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d16x0,d17x0]
                      ·rcases splitGap53 h.q.hp (by decide) (695) with d18x0|d18x0
                       ·linarith only[h.q.he.2,hg,high.eq,eq7,d14x0,d17x0,d18x0]
                       ·rcases splitMultiple53 hkpe (by decide) (566) with d19x0|d19x0
                        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d18x0,d19x0]
                        ·rcases splitMultiple53 hgap (by decide) (349) with d20x0|d20x0
                         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d19x0,d20x0]
                         ·rcases splitGap53 h.modT (by decide) (388) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d20x0,d21x0]
                          ·rcases splitMultiple53 hkpe (by decide) (568) with d22x0|d22x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,high.eq,high.w2,g0x0,wax0,wax1,d20x0,d21x0,d22x0]
                           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d22x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d10x0,d11x0]
      ·linarith only[d0x0,d1x4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d0x3]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (1365) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
       ·rcases splitMultiple53 hkpe (by decide) (555) with d3x0|d3x0
        ·linarith only[h.q.hi,h.q.ha,high.eq,high.w2,g0x0,wax0,d0x1,d1x0,d2x0,d3x0]
        ·rcases splitMultiple53 hwke (by decide) (2477) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d3x0,d4x0]
         ·rcases splitMultiple53 hgap (by decide) (342) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d4x0,d5x0]
          ·rcases splitMultiple53 hkpe (by decide) (557) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d5x0,d6x0,d7x0]
            ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d7x0]
           ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d6x0,d7x0]
            ·rcases splitMultiple53 hwke (by decide) (2490) with d8x0|d8x0
             ·rcases splitMultiple53 htri (by decide) (-1) with d9x0|d9x0
              ·linarith only[h.q.he.2,h.q.ha,lm,d0x1,d1x0,d9x0]
              ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 htri (by decide) (-1) with d9x0|d9x0
              ·linarith only[h.q.he.2,h.q.ha,lm,d0x1,d1x0,d9x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d7x0,d9x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At2048x65

section UnitPointG128Skip63
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG128_skip_0_63:MixRules62 .skip 128 ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,z0x0,z0x1,d1x2,d1x3]
    ·rcases step53 p (539) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,z0x0,z0x1,d1x3,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d3x0,d3x1,d3x5,ve,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,rb,ez,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,rb,ez,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (115) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x0]
     ·rcases step53 r (114) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 a (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d5x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d5x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,d0x0,d4x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with d4x0|d4x0
        ·linarith only[h.q.he.2,d0x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (57) with d4x0|d4x0
        ·linarith only[h.q.he.2,d0x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·linarith only[ay,d3x1,d4x0]
        ·rcases step53 r (116) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,wax0,wax1,d2x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d1x0,d2x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d2x1,d2x2]
     ·rcases step53 r (116) with d2x0|d2x0
      ·linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,d1x0,d1x1,d1x5,d2x0]
   ·rcases step53 r (102) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d1x1,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,d0x0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
     ·rcases step53 p (1013) with d1x0|d1x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x2,d0x3,d1x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (85) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d2x0]
       ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
        ·linarith only[h.q.he.2,d2x0,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,d0x0,d0x3,d1x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x2,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d3x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d5x0]
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases step53 r (256) with d6x0|d6x0
         ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x0,d6x0]
        ·rcases step53 k (256) with d6x0|d6x0
         ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d1x0,d4x0,d5x1,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d6x0]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[ay,d4x1,d5x0]
        ·rcases step53 k (256) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d4x1,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x1,d6x0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x1,d3x2]
     ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d2x0,d2x1,d3x0]
      ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d2x1,d2x5,d3x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPointG128Skip63

section UnitLocalF128At1024x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalF128At1024x65
