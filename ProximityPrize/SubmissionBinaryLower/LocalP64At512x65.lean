import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option Elab.async false

set_option linter.all false

section UnitLocalE32At32x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalE32At32x65_1:EvenRules53 32 ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,hz.hw,d0x0]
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
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,high.eq,d0x0,d2x0,d3x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ay,cm,hg,ie,high.eq,d0x0,d1x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,high.eq,d0x0,d1x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,d0x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x1,d4x0,d6x0]
        ·rcases step53 w (43) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,d1x0,d2x0,d3x1,d6x0,d7x0]
         ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d1x0,d2x0,d3x1,d5x0,d6x0,d7x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
      ·rcases step53 T (10) with d5x0|d5x0
       ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pos,ya,ie,lm,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d6x0,d7x0]
         ·rcases step53 k (26) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,um,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d6x0,d8x0]
        ·linarith only[un,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,un,ya,lm,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
         ·linarith only[um,d5x0,d7x0]
         ·rcases step53 p (4) with d8x0|d8x0
          ·rcases step53 a (5) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d3x1,d4x0,d6x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·linarith only[ay,d9x0,d10x0]
            ·rcases step53 r (24) with d11x0|d11x0
             ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d7x0,d8x0,d12x0]
          ·rcases step53 k (26) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d9x0]
           ·rcases step53 p (6) with d10x0|d10x0
            ·rcases step53 w (45) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,d0x0,d1x0,d6x0,d7x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d7x0,d8x0,d9x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d12x0]
            ·rcases step53 w (45) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d2x0,d4x0,d6x0,d7x0,d9x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d7x0,d9x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d10x0,d12x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 p (7) with d5x0|d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x1,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,d1x0,d2x0,d3x0,d4x1,d5x0,d6x0]
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,yn,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x1,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,d1x0,d2x0,d3x0,d4x1,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d1x0,d4x3,d5x0]
       ·rcases step53 p (79) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d3x0,d4x3,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d4x3]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x1,d4x2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d5x0|d5x0
       ·rcases step53 k (27) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d7x0|d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·rcases step53 a (2) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d12x0|d12x0
              ·linarith only[ay,d3x1,d12x0]
              ·rcases step53 r (22) with d13x0|d13x0
               ·linarith only[hg,lm,d2x0,d3x1,d4x1,d9x0,d13x0]
               ·linarith only[high.eq,d0x0,d1x0,d6x0,d11x0,d13x0]
             ·rcases step53 p (54) with d12x0|d12x0
              ·linarith only[h.q.he.2,lm,high.w5,d0x0,d1x0,d2x0,d3x3,d9x0,d10x0,d12x0]
              ·linarith only[h.q.hc,h.pay.pole.1,un,ay,lm,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0,d12x0]
            ·linarith only[high.w5,d0x0,d1x0,d2x0,d4x1,d6x0,d9x0,d10x0]
           ·linarith only[h.q.he.2,d2x0,d4x1,d9x0]
          ·linarith only[h.q.he.2,h.bi,d2x0,d4x1,d8x0]
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·linarith only[ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d6x0,d7x0,d9x0]
           ·linarith only[h.q.he.2,d2x0,d4x1,d9x0]
          ·linarith only[h.q.he.2,h.bi,d2x0,d4x1,d8x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d2x0,d4x1,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (12) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d3x3,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d5x0,d7x0,d8x0]
       ·rcases step53 k (27) with d6x0|d6x0
        ·linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d2x0,d4x1,d7x0]
         ·rcases step53 p (12) with d8x0|d8x0
          ·rcases step53 w (47) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,d2x0,d5x0,d6x0,d7x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d10x0|d10x0
            ·linarith only[h.q.he.2,ay,high.eq,high.w5,d1x0,d2x0,d4x1,d9x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (13) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d4x1,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d8x0,d11x0,d12x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d12x0,d13x0,d14x0]
                ·linarith only[h.q.he.2,d2x0,d4x1,d14x0]
               ·linarith only[h.q.he.2,h.bi,d2x0,d4x1,d13x0]
          ·rcases step53 r (26) with d9x0|d9x0
           ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d4x1,d5x0,d9x0]
           ·rcases step53 w (47) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,d2x0,d5x0,d6x0,d7x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·linarith only[h.q.he.2,ay,high.eq,high.w5,d1x0,d2x0,d4x1,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (13) with d12x0|d12x0
              ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d4x1,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d12x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalE32At32x65

section UnitLocalP64At1024x65
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def price12fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17952226 (.sub (.v 0) (.v 1))) (.mul 17713731 (.v 1))) (.mul (-16638065) (.v 2))) (.mul 4236130 (.v 3))) (.mul 9511250 (.sub (.v 4) (.v 5)))) (.mul (-13746780) (.v 6))) (.mul (-3593074) (.sub (.v 7) (.v 5)))) (.mul 912448 (.v 8))) (.mul 250106 (.v 9))) (.mul 1679983 (.v 10))) (.mul 1075819 (.v 11))) (.mul 176268 (.v 12))) (.mul 368158 (.v 13))) (.mul 457494 (.v 14))) (.k 0)
private noncomputable def price12fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def price12fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def price12fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def price12fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def price12fr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def price12fr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def price12fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def price12fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def price12fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price12fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def price12fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def price12fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def price12fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def price12fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def price12fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def price12fr16:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def price12fr17:FQ.R:=.le (.mul 0 (.k 1024)) (.v 14)
private noncomputable def price12fr18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def price12fr19:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def price12fr20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def price12fr21:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def price12fr22:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def price12fr23:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def price12fr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 1024)
private noncomputable def price12fr25:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def price12fr26:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def price12fr27:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def price12fr28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def price12fr29:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def price12fr30:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def price12fr31:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def price12fr32:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def price12fr33:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def price12fr34:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def price12fr35:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def price12fr36:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def price12fr37:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def price12fr38:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def price12fr39:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def price12fr40:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def price12fr41:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def price12fr42:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def price12fr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def price12fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def price12fr45:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def price12fr46:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def price12fr47:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def price12fr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def price12fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def price12fr50:FQ.R:=.le (.v 9) (.k 5019)
private noncomputable def price12fr51:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def price12fr52:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def price12fr53:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def price12fr54:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def price12fr55:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def price12fr56:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def price12fr57:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def price12fr58:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def price12fr59:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def price12fr60:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def price12fr61:FQ.R:=.le (.add (.k 5019) (.k 1)) (.v 9)
private noncomputable def price12fr62:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def price12fr63:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def price12fr64:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def price12fr65:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def price12fr66:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def price12fr67:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def price12fr68:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price12fr69:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def price12fr70:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def price12fr71:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def price12fr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def price12fr73:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def price12fr74:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def price12fr75:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def price12fr76:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def price12fr77:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17952226 (.sub (.v 0) (.v 1))) (.mul 17713731 (.v 1))) (.mul (-16638065) (.v 2))) (.mul 4236130 (.v 3))) (.mul 9511250 (.sub (.v 4) (.v 5)))) (.mul (-13746780) (.v 6))) (.mul (-3593074) (.sub (.v 7) (.v 5)))) (.mul 912448 (.v 8))) (.mul 50 (.v 6))) (.mul 250106 (.v 9))) (.mul 1679983 (.v 10))) (.mul (-4554459) (.v 11))) (.mul 1075819 (.v 12))) (.mul 176268 (.v 13))) (.mul 368158 (.v 14))) (.mul 457494 (.v 15))) (.k 0)
private noncomputable def price12fr78:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def price12fr79:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def price12fr80:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def price12fr81:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def price12fr82:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def price12fr83:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def price12fr84:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def price12fr85:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def price12fr86:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def price12fr87:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def price12fr88:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def price12fr89:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def price12fr90:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def price12fr91:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 1024))
private noncomputable def price12fr92:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def price12fr93:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def price12fr94:FQ.R:=.le (.v 3) (.k 512)
private noncomputable def price12fr95:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 3)
private noncomputable def price12fr96:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def price12fr97:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def price12fr98:FQ.R:=.eq (.v 11) (.mul 2 (.k 1024))
private noncomputable def price12fr99:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def price12fr100:FQ.R:=.eq (.v 11) (.mul 3 (.k 1024))
private noncomputable def price12fr101:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def price12fr102:FQ.R:=.le (.mul 4 (.k 1024)) (.v 11)
private noncomputable def price12fr103:FQ.R:=.le (.mul 4 (.k 1024)) (.v 8)
private noncomputable def price12fr104:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def price12fr105:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 1024))
private noncomputable def price12fr106:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 1))
private noncomputable def price12fr107:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def price12fr108:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def price12fr109:FQ.R:=.le (.v 1) (.k 1025)
private noncomputable def price12fr110:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def price12fr111:FQ.R:=.le (.add (.k 1025) (.k 1)) (.v 0)
private noncomputable def price12fr112:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 512))
private noncomputable def price12fr113:FQ.R:=.le (.mul 2 (.add (.k 512) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price12fr114:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def price12fr115:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def price12fr116:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def price12fr117:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price12fr118:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def price12fr119:FQ.R:=.le (.neg (.k 1024)) (.v 14)
private noncomputable def price12fr120:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def price12fr121:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 15)
private noncomputable def price12fr122:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def price12fr123:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def price12fr124:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def price12fr125:FQ.R:=.le (.v 17) (.mul 2 (.k 1024))
private noncomputable def price12fr126:FQ.R:=.le (.mul 2 (.k 1024)) (.v 13)
private noncomputable def price12fr127:FQ.R:=.le (.mul 1 (.k 1024)) (.v 15)
private noncomputable def price12fr128:FQ.R:=.le (.v 16) (.mul 2 (.k 1024))
private noncomputable def price12fr129:FQ.R:=.le (.v 17) (.mul 3 (.k 1024))
private noncomputable def price12fr130:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def price12fr131:FQ.R:=.le (.mul 6 (.k 1024)) (.v 15)
private noncomputable def price12fr132:FQ.R:=.le (.v 16) (.mul 3 (.k 1024))
private noncomputable def price12fr133:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def price12fr134:FQ.R:=.le (.mul 4 (.k 1024)) (.v 13)
private noncomputable def price12fr135:FQ.R:=.le (.mul 3 (.k 1024)) (.v 14)
private noncomputable def price12fr136:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def price12fr137:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def price12fr138:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def price12fr139:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def price12fr140:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def price12fr141:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def price12fr142:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def price12fr143:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def price12fr144:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price12fr145:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 1024))) (.v 14)
private noncomputable def price12fr146:FQ.R:=.le (.mul 2 (.k 1024)) (.v 11)
private noncomputable def price12fr147:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def price12fr148:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def price12fr149:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def price12fr150:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 1024))) (.v 14)
private noncomputable def price12fr151:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def price12fr152:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def price12fr153:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def price12fr154:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def price12fr155:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def price12fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 1024))
private noncomputable def price12fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 1024))
private noncomputable def price12fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 1024))
private noncomputable def price12fr159:FQ.R:=.le (.v 4) (.k 1023)
private noncomputable def price12fr160:FQ.R:=.le (.add (.k 1023) (.k 1)) (.v 0)
private noncomputable def price12fr161:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 511))
private noncomputable def price12fr162:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def price12fr163:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def price12fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 1024))
private noncomputable def price12fr165:FQ.R:=.le (.mul 2 (.add (.k 511) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def price12fr166:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def price12fr167:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def price12fr168:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def price12fr169:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 1024))
private noncomputable def price12fr170:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def price12fr171:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 4 (.k 1024))
private noncomputable def price12fr172:FQ.R:=.le (.v 4) (.k 819)
private noncomputable def price12fr173:FQ.R:=.le (.v 4) (.k 818)
private noncomputable def price12fr174:FQ.R:=.le (.add (.k 818) (.k 1)) (.v 4)
private noncomputable def price12fr175:FQ.R:=.le (.v 3) (.k 613)
private noncomputable def price12fr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 1024))
private noncomputable def price12fr177:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def price12fr178:FQ.R:=.le (.add (.k 613) (.k 1)) (.v 3)
private noncomputable def price12fr179:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def price12fr180:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def price12fr181:FQ.R:=.le (.add (.k 819) (.k 1)) (.v 0)
private noncomputable def price12fr182:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 409))
private noncomputable def price12fr183:FQ.R:=.le (.mul 2 (.add (.k 409) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price12fr184:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def price12fr185:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def price12fr186:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def price12fr187:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def price12fr188:FQ.R:=.le (.v 4) (.k 820)
private noncomputable def price12fr189:FQ.R:=.le (.add (.k 820) (.k 1)) (.v 4)
private noncomputable def price12fr190:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def price12fr191:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def price12fr192:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 4 (.k 1024))
private noncomputable def price12fr193:FQ.R:=.le (.v 1) (.k 820)
private noncomputable def price12fr194:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 1024))
private noncomputable def price12fr195:FQ.R:=.le (.mul 0 (.k 1024)) (.v 15)
private noncomputable def price12fr196:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def price12fr197:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def price12fr198:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 1024))
private noncomputable def price12fr199:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def price12fr200:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def price12fr201:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def price12fr202:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def price12fr203:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 340))
private noncomputable def price12fr204:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def price12fr205:FQ.R:=.le (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))))
private noncomputable def price12fr206:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def price12fr207:FQ.R:=.eq (.v 9) (.k 1024)
private noncomputable def price12fr208:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def price12fr209:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 18 (.v 8))) (.mul 10 (.v 4))) (.v 7)
private noncomputable def price12fr210:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def price12fr211:FQ.R:=.le (.v 8) (.k 760)
private noncomputable def price12fr212:FQ.R:=.le (.v 7) (.k 3351)
private noncomputable def price12fr213:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def price12fr214:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def price12fr215:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def price12fr216:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def price12fr217:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def price12fr218:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def price12fr219:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def price12fr220:FQ.R:=.le (.v 2) (.k 1108)
private noncomputable def price12fr221:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def price12fr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 1024))
private noncomputable def price12fr223:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def price12fr224:FQ.R:=.le (.v 10) (.k 760)
private noncomputable def price12fr225:FQ.R:=.le (.v 9) (.k 3351)
private noncomputable def price12fr226:FQ.R:=.le (.add (.k 1108) (.k 1)) (.v 3)
private noncomputable def price12fr227:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def price12fr228:FQ.R:=.le (.v 5) (.k 1366)
private noncomputable def price12fr229:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def price12fr230:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def price12fr231:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def price12fr232:FQ.R:=.eq (.v 5) (.k 1024)
private noncomputable def price12fr233:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def price12fr234:FQ.R:=.le (.v 1) (.k 1109)
private noncomputable def price12fr235:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 1))
private noncomputable def price12fr236:FQ.R:=.eq (.v 7) (.k 1024)
private noncomputable def price12fr237:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 4))) (.mul 7 (.k 1024))
private noncomputable def price12fr238:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 0)) (.mul 4 (.v 4))) (.v 8)) (.v 3))) (.mul 18 (.v 6))) (.mul 10 (.v 2))) (.v 5)
private noncomputable def price12fr239:FQ.R:=.le (.v 6) (.k 760)
private noncomputable def price12fr240:FQ.R:=.le (.v 4) (.k 1366)
private noncomputable def price12fr241:FQ.R:=.le (.v 5) (.k 3406)
private noncomputable def price12fr242:FQ.R:=.le (.add (.k 1109) (.k 1)) (.v 0)
private noncomputable def price12fr243:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price12fr244:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def price12fr245:FQ.R:=.le (.add (.k 1109) (.k 1)) (.v 3)
private noncomputable def price12fr246:FQ.R:=.le (.v 7) (.k 1366)
private noncomputable def price12fr247:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def price12fr248:FQ.R:=.le (.add (.k 1366) (.k 1)) (.v 4)
private noncomputable def price12fr249:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 341))
private noncomputable def price12fr250:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price12fr251:FQ.R:=.le (.add (.k 3351) (.k 1)) (.v 9)
private noncomputable def price12fr252:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price12fr253:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def price12fr254:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def price12fr255:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def price12fr256:FQ.R:=.le (.add (.k 1108) (.k 1)) (.v 1)
private noncomputable def price12fr257:FQ.R:=.le (.v 5) (.k 3355)
private noncomputable def price12fr258:FQ.R:=.le (.add (.k 760) (.k 1)) (.v 1)
private noncomputable def price12fr259:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 190))
private noncomputable def price12fr260:FQ.R:=.le (.mul 4 (.add (.k 190) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def price12fr261:FQ.R:=.le (.add (.k 3355) (.k 1)) (.v 9)
private noncomputable def price12fr262:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def price12fr263:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 189))
private noncomputable def price12fr264:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def price12fr265:FQ.R:=.le (.v 1) (.k 760)
private noncomputable def price12fr266:FQ.R:=.le (.mul 4 (.add (.k 189) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def price12fr267:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def price12fr268:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 189))
private noncomputable def price12fr269:FQ.R:=.le (.mul 4 (.add (.k 189) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def price12fr270:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def price12fr271:FQ.R:=.le (.v 3) (.k 1109)
private noncomputable def price12fr272:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def price12fr273:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def price12fr274:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def price12fr275:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def price12fr276:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def price12fr277:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price12fr278:FQ.R:=.le (.v 2) (.k 1109)
private noncomputable def price12fr279:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def price12fr280:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def price12fr281:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price12fr282:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def price12fr283:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def price12fr284:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def price12fr285:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def price12fr286:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def price12fr287:FQ.R:=.le (.mul 8 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price12fr288:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 1024))
private noncomputable def price12fr289:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 1024))
private noncomputable def price12fr290:FQ.R:=.le (.mul 11 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price12fr291:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 1024))
private noncomputable def price12fr292:FQ.R:=.eq (.v 4) (.mul 3 (.k 1024))
private noncomputable def price12fr293:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 1023))
private noncomputable def price12fr294:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def price12fr295:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def price12fr296:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 1024))
private noncomputable def price12fr297:FQ.R:=.le (.mul 2 (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price12fr298:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def price12fr299:FQ.R:=.le (.v 4) (.k 2048)
private noncomputable def price12fr300:FQ.R:=.le (.add (.k 2048) (.k 1)) (.v 4)
private noncomputable def price12fr301:FQ.R:=.le (.v 7) (.k 4096)
private noncomputable def price12fr302:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def price12fr303:FQ.R:=.eq (.v 7) (.mul 3 (.k 1024))
private noncomputable def price12fr304:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 1024))
private noncomputable def price12fr305:FQ.R:=.le (.mul 2 (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def price12fr306:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def price12fr307:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def price12fr308:FQ.R:=.le (.add (.k 4096) (.k 1)) (.v 6)
private noncomputable def price12fr309:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def price12fr310:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def price12fr311:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def price12fr312:FQ.R:=.eq (.v 6) (.mul 3 (.k 1024))
private noncomputable def price12fr313:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 1024))
private noncomputable def price12fr314:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def price12fr315:FQ.R:=.le (.v 3) (.k 2048)
private noncomputable def price12fr316:FQ.R:=.le (.add (.k 2048) (.k 1)) (.v 3)
private noncomputable def price12fr317:FQ.R:=.eq (.v 5) (.mul 3 (.k 1024))
private noncomputable def price12fr318:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def price12fr319:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 1024))
private noncomputable def price12fr320:FQ.R:=.le (.mul 2 (.add (.k 1024) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price12fr321:FQ.R:=.le (.mul 17 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def price12frc0:List FQ.C:=[⟨[price12fr142,price12fr137],[1,1]⟩]
private theorem price12frk0:FQ.allOk 1 price12frc0=true:=by decide +kernel
@[reducible] private noncomputable def price12frc1:List FQ.C:=[⟨[price12fr110,price12fr111,price12fr112],[1,1,1]⟩,⟨[price12fr110,price12fr142,price12fr143],[1,1,1]⟩,⟨[price12fr110,price12fr160,price12fr161],[1,1,1]⟩,⟨[price12fr110,price12fr181,price12fr182],[1,1,1]⟩,⟨[price12fr185,price12fr142,price12fr143],[1,1,1]⟩,⟨[price12fr185,price12fr214,price12fr143],[1,1,1]⟩,⟨[price12fr137,price12fr258,price12fr259],[2,1,1]⟩,⟨[price12fr264,price12fr265,price12fr266],[2,1,1]⟩,⟨[price12fr267,price12fr258,price12fr268],[2,1,1]⟩,⟨[price12fr137,price12fr294,price12fr295],[2,1,1]⟩]
private theorem price12frk1:FQ.allOk 2 price12frc1=true:=by decide +kernel
@[reducible] private noncomputable def price12frc2:List FQ.C:=[⟨[price12fr104,price12fr105,price12fr106,price12fr107,price12fr108,price12fr109],[12,1,6,(-6),2,10]⟩,⟨[price12fr104,price12fr191,price12fr192,price12fr107,price12fr108,price12fr193],[12,(-6),1,(-6),2,10]⟩]
private theorem price12frk2:FQ.allOk 5 price12frc2=true:=by decide +kernel
@[reducible] private noncomputable def price12frc3:List FQ.C:=[⟨[price12fr18,price12fr19,price12fr20,price12fr152,price12fr171,price12fr174,price12fr175],[28,12,4,4,(-1),4,12]⟩,⟨[price12fr199,price12fr20,price12fr200,price12fr8,price12fr201,price12fr202,price12fr203],[5,3,3,3,4,1,6]⟩,⟨[price12fr199,price12fr20,price12fr200,price12fr201,price12fr202,price12fr262,price12fr249],[5,3,3,4,1,3,6]⟩,⟨[price12fr199,price12fr2,price12fr280,price12fr281,price12fr282,price12fr283],[2,1,1,1,(-3),1]⟩,⟨[price12fr199,price12fr20,price12fr200,price12fr8,price12fr202,price12fr292,price12fr293],[5,3,3,3,1,(-4),6]⟩,⟨[price12fr199,price12fr20,price12fr200,price12fr202,price12fr292,price12fr262,price12fr319],[5,3,3,1,(-4),3,6]⟩]
private theorem price12frk3:FQ.allOk 6 price12frc3=true:=by decide +kernel
@[reducible] private noncomputable def price12frc4:List FQ.C:=[⟨[price12fr18,price12fr19,price12fr20,price12fr21,price12fr162,price12fr163,price12fr164,price12fr165],[14,4,2,2,2,6,1,2]⟩,⟨[price12fr229,price12fr230,price12fr231,price12fr232,price12fr233,price12fr137,price12fr234],[4,4,12,8,3,12,12]⟩,⟨[price12fr199,price12fr20,price12fr200,price12fr230,price12fr231,price12fr232,price12fr248,price12fr249],[2,3,3,1,3,2,3,3]⟩,⟨[price12fr20,price12fr309,price12fr230,price12fr231,price12fr37,price12fr310],[3,3,1,2,1,2]⟩,⟨[price12fr199,price12fr200,price12fr231,price12fr280,price12fr317,price12fr282,price12fr318,price12fr319],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem price12frk4:FQ.allOk 7 price12frc4=true:=by decide +kernel
@[reducible] private noncomputable def price12frc5:List FQ.C:=[⟨[price12fr8,price12fr18,price12fr19,price12fr20,price12fr21,price12fr22,price12fr23,price12fr24,price12fr25],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[price12fr8,price12fr18,price12fr19,price12fr20,price12fr21,price12fr22,price12fr23,price12fr67,price12fr25],[1,51,43,2,2,1,4,1,1]⟩,⟨[price12fr18,price12fr19,price12fr52,price12fr20,price12fr152,price12fr153,price12fr154,price12fr155,price12fr156],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[price12fr18,price12fr19,price12fr52,price12fr20,price12fr152,price12fr153,price12fr154,price12fr155,price12fr157],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[price12fr18,price12fr19,price12fr52,price12fr20,price12fr152,price12fr153,price12fr155,price12fr158,price12fr159],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[price12fr18,price12fr19,price12fr20,price12fr152,price12fr153,price12fr154,price12fr155,price12fr158,price12fr166],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[price12fr18,price12fr52,price12fr20,price12fr152,price12fr153,price12fr155,price12fr171,price12fr172,price12fr137],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[price12fr18,price12fr19,price12fr52,price12fr20,price12fr152,price12fr153,price12fr155,price12fr171,price12fr173],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[price12fr20,price12fr200,price12fr215,price12fr216,price12fr217,price12fr218,price12fr219,price12fr220],[12,8,4,4,12,8,3,12]⟩,⟨[price12fr20,price12fr215,price12fr216,price12fr217,price12fr218,price12fr219,price12fr227,price12fr228,price12fr220],[12,12,4,12,8,5,8,8,20]⟩,⟨[price12fr229,price12fr253,price12fr254,price12fr255,price12fr218,price12fr233,price12fr256,price12fr257,price12fr137],[20,4,4,8,40,7,4,4,164]⟩,⟨[price12fr276,price12fr216,price12fr217,price12fr218,price12fr219,price12fr277,price12fr244,price12fr278],[14,4,12,8,3,6,6,12]⟩,⟨[price12fr18,price12fr20,price12fr152,price12fr155,price12fr312,price12fr313,price12fr314,price12fr315,price12fr137],[32,8,8,(-4),(-8),(-1),4,20,24]⟩]
private theorem price12frk5:FQ.allOk 8 price12frc5=true:=by decide +kernel
@[reducible] private noncomputable def price12frc6:List FQ.C:=[⟨[price12fr18,price12fr19,price12fr20,price12fr152,price12fr179,price12fr153,price12fr155,price12fr171,price12fr172,price12fr180],[14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[price12fr229,price12fr18,price12fr235,price12fr236,price12fr237,price12fr238,price12fr239,price12fr240,price12fr241,price12fr242],[20,40,20,40,5,4,72,40,4,180]⟩,⟨[price12fr18,price12fr20,price12fr21,price12fr302,price12fr303,price12fr304,price12fr305,price12fr306,price12fr307,price12fr308],[5,2,2,13,26,1,9,13,3,19]⟩]
private theorem price12frk6:FQ.allOk 9 price12frc6=true:=by decide +kernel
@[reducible] private noncomputable def price12frc7:List FQ.C:=[⟨[price12fr20,price12fr28,price12fr204,price12fr205,price12fr206,price12fr207,price12fr208,price12fr209,price12fr210,price12fr211,price12fr212,price12fr213],[315,80,315,105,480,540,80,8,170,144,8,125]⟩]
private theorem price12frk7:FQ.allOk 11 price12frc7=true:=by decide +kernel
@[reducible] private noncomputable def price12frc8:List FQ.C:=[⟨[price12fr0,price12fr1,price12fr2,price12fr3,price12fr4,price12fr5,price12fr6,price12fr7,price12fr8,price12fr9,price12fr10,price12fr11,price12fr12,price12fr13,price12fr14,price12fr15],[2,1824896,8912959,476390,600,2151638,500212,3359966,980857,10856695,980257,15656608,(-8471060),352536,736316,914988]⟩,⟨[price12fr0,price12fr1,price12fr2,price12fr3,price12fr4,price12fr6,price12fr7,price12fr8,price12fr9,price12fr10,price12fr11,price12fr12,price12fr13,price12fr14,price12fr16,price12fr17],[2,1824896,8912959,476390,600,500212,3359966,980857,10856695,980257,15656608,(-8471060),352536,736316,2151638,914988]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr37,price12fr2,price12fr20,price12fr4,price12fr5,price12fr6,price12fr41,price12fr70,price12fr30,price12fr71,price12fr72,price12fr73,price12fr74],[2,1824896,352536,8273414,24115842,3037006,3513996,2151638,500212,3359966,5116420,19220146,15350348,4755625,736316,914988]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr37,price12fr2,price12fr20,price12fr4,price12fr6,price12fr41,price12fr70,price12fr30,price12fr71,price12fr72,price12fr16,price12fr17],[2,1824896,352536,736316,8273414,24115842,3037006,3513996,500212,3359966,5116420,19220146,15350348,4755625,2151638,914988]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr37,price12fr2,price12fr20,price12fr4,price12fr5,price12fr6,price12fr41,price12fr70,price12fr30,price12fr71,price12fr75,price12fr76],[2,1824896,352536,736316,8273414,24115842,3037006,3513996,2151638,500212,3359966,5116420,19220146,15350348,3840637,914988]⟩]
private theorem price12frk8:FQ.allOk 15 price12frc8=true:=by decide +kernel
@[reducible] private noncomputable def price12frc9:List FQ.C:=[⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr18,price12fr28,price12fr3,price12fr5,price12fr29,price12fr30,price12fr10,price12fr11,price12fr31,price12fr32,price12fr33,price12fr34,price12fr35],[18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,2821925,44220269,44863669,147136262,11221840,106007810,(-41506265),8234892,1679983]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr18,price12fr3,price12fr5,price12fr8,price12fr30,price12fr10,price12fr11,price12fr31,price12fr32,price12fr33,price12fr34,price12fr36,price12fr35],[54,49272192,9518472,19880532,307190983,12878730,58094226,99866514,200387007,184524264,318105479,67528620,441326737,(-135806495),24704676,2821925,5039949]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr37,price12fr2,price12fr3,price12fr5,price12fr38,price12fr7,price12fr8,price12fr30,price12fr10,price12fr33,price12fr34,price12fr36,price12fr39],[6,5474688,1057608,2208948,653926,49100904,1430970,6454914,69484764,10079898,5496336,58822998,20502696,(-30603301),2744964,500212,76987944]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr40,price12fr2,price12fr18,price12fr28,price12fr3,price12fr5,price12fr38,price12fr41,price12fr11,price12fr33,price12fr34,price12fr42,price12fr43],[2,1824896,352536,736316,4421738,1761422,23051286,1832112,476990,2151638,2501060,5918176,30664768,(-4619125),914988,2558210,250106]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr37,price12fr2,price12fr18,price12fr3,price12fr5,price12fr38,price12fr7,price12fr8,price12fr10,price12fr11,price12fr33,price12fr34,price12fr44],[2,1824896,352536,736316,3750390,6763542,11709150,476990,2151638,7503180,3359966,11836352,11836352,10656288,(-4619125),914988,250106]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr18,price12fr45,price12fr3,price12fr5,price12fr46,price12fr41,price12fr9,price12fr11,price12fr33,price12fr34,price12fr42,price12fr47,price12fr48],[2,1824896,352536,736316,13051846,2400,476990,2151638,1320020,5038665,1759022,23163988,(-4619125),914988,1678699,3750390,250106]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr3,price12fr5,price12fr38,price12fr41,price12fr30,price12fr33,price12fr34,price12fr42,price12fr49,price12fr50,price12fr51,price12fr52,price12fr53],[58,52921984,10223544,21353164,13832710,62397502,1054322580,171627104,715357170,(-225336025),26534652,74188090,16391214,18276280,249650600,529379008,256974540]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr37,price12fr2,price12fr3,price12fr5,price12fr38,price12fr41,price12fr11,price12fr33,price12fr34,price12fr42,price12fr49,price12fr51,price12fr54],[2,1824896,352536,736316,25590982,845366,476990,2151638,23425596,5918176,652048,(-4619125),914988,2558210,250106,31972034,3417116]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr37,price12fr3,price12fr5,price12fr38,price12fr7,price12fr41,price12fr9,price12fr30,price12fr33,price12fr34,price12fr49,price12fr51,price12fr55],[2,1824896,352536,736316,16185000,476990,2151638,20008480,1184930,2175036,7486280,2571750,(-4619125),914988,250106,30704380,652048]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr2,price12fr3,price12fr5,price12fr7,price12fr33,price12fr34,price12fr49,price12fr50,price12fr56,price12fr57,price12fr58,price12fr59,price12fr60],[30,27373440,5288040,11044740,366998646,7154850,32274570,50399490,(-70916995),13724820,3914602,326024,499141950,313168160,177545280,392830390,725589560]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr2,price12fr18,price12fr3,price12fr5,price12fr38,price12fr7,price12fr8,price12fr10,price12fr11,price12fr33,price12fr34,price12fr49,price12fr61],[2,1824896,352536,736316,19768062,21710830,476990,2151638,1280,3359966,11835712,11836032,15657448,(-2118225),914988,16,500180]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr18,price12fr3,price12fr29,price12fr65,price12fr66,price12fr30,price12fr10,price12fr11,price12fr31,price12fr32,price12fr33,price12fr16,price12fr17],[24,21898752,4230432,8835792,93247408,5723880,962595,83571912,1679983,165359282,39312054,124288789,962595,174037037,(-44141800),25819656,10979856]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr18,price12fr28,price12fr3,price12fr5,price12fr29,price12fr30,price12fr10,price12fr11,price12fr31,price12fr32,price12fr68,price12fr69,price12fr35],[18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,2821925,44220269,44863669,147136262,11221840,106007810,41506265,8234892,1679983]⟩,⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr18,price12fr3,price12fr5,price12fr7,price12fr8,price12fr30,price12fr10,price12fr11,price12fr31,price12fr32,price12fr68,price12fr69,price12fr36],[6,5474688,1057608,2208948,42905576,1430970,6454914,10079898,5496336,17225274,20502696,42251650,7503180,19729934,11356315,2744964,500212]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr8,price12fr78,price12fr70,price12fr79,price12fr16,price12fr80,price12fr81],[1,176268,368158,13746730,2441748,1524603,1763098,1075819,250106,1679983,6207407,9585673,2539910,912448,11720537,457494,7681274]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr78,price12fr79,price12fr86,price12fr87,price12fr88,price12fr89,price12fr90],[6,1057608,2208948,75010480,82583630,14227438,15658408,6454914,1500636,10079898,15349260,5474688,21845498,21852066,29315398,1475009,2744964]⟩,⟨[price12fr77,price12fr74,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr8,price12fr78,price12fr79,price12fr16,price12fr91,price12fr14,price12fr90,price12fr81],[6,2208948,82480380,9570668,14227438,15658408,6454914,1500636,10079898,1685702,37194758,5474688,80482862,1475009,1057608,2744964,51167464]⟩,⟨[price12fr77,price12fr1,price12fr74,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr92,price12fr88,price12fr91,price12fr14,price12fr90,price12fr93,price12fr58,price12fr94],[1,912448,368158,3609279,4823341,2295118,1075819,250106,1679983,2766718,10980012,(-1058870),176268,457494,4554459,5918176,10123022]⟩,⟨[price12fr77,price12fr1,price12fr74,price12fr37,price12fr2,price12fr3,price12fr13,price12fr6,price12fr7,price12fr88,price12fr91,price12fr14,price12fr90,price12fr51,price12fr93,price12fr58,price12fr95],[2,1824896,736316,15657108,35427462,476990,2151638,500212,3359966,11836352,1796537,352536,914988,33276130,9108918,11836352,15658408]⟩,⟨[price12fr77,price12fr1,price12fr74,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr91,price12fr14,price12fr90,price12fr56,price12fr58,price12fr93,price12fr113],[6,5474688,2208948,31312916,60738132,14227438,15658408,6454914,1500636,10079898,1475009,1057608,2744964,37194758,35509056,27326754,51167464]⟩,⟨[price12fr77,price12fr1,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr8,price12fr9,price12fr133,price12fr93,price12fr134,price12fr135,price12fr131,price12fr136,price12fr137],[1,912448,14676151,7590059,7828554,1075819,250106,1679983,7828554,13746730,(-4235480),4554459,176268,368158,457494,15656458,19280166]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr46,price12fr133,price12fr93,price12fr134,price12fr135,price12fr131,price12fr51,price12fr58,price12fr138],[3,2737344,15656458,7113719,7829204,3227457,750318,5039949,25583732,2950018,13663377,528804,1104474,1372482,18597379,17754528,30369066]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr3,price12fr13,price12fr6,price12fr70,price12fr133,price12fr93,price12fr134,price12fr135,price12fr131,price12fr51,price12fr136,price12fr139,price12fr96,price12fr140],[1,912448,13746730,238495,1075819,250106,11795555,3593074,4554459,176268,368158,457494,16638065,3966351,5877379,1679983,5918176]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr3,price12fr13,price12fr6,price12fr7,price12fr9,price12fr133,price12fr93,price12fr134,price12fr135,price12fr131,price12fr51,price12fr141],[1,912448,7828554,11795555,238495,1075819,250106,1679983,5918176,3593074,4554459,176268,368158,457494,16638065,7829204]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr118,price12fr93,price12fr134,price12fr135,price12fr131,price12fr56,price12fr58,price12fr144],[3,2737344,15656458,30369066,5638710,6354195,3227457,750318,5039949,1475009,13663377,528804,1104474,1372482,18597379,17754528,25583732]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr19,price12fr3,price12fr13,price12fr6,price12fr7,price12fr93,price12fr176,price12fr14,price12fr119,price12fr177,price12fr58,price12fr138,price12fr174,price12fr178],[2,1824896,27493460,33276130,476990,2151638,500212,3359966,9108918,1796537,352536,736316,914988,11836352,68703592,11836352,15658408]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr93,price12fr176,price12fr14,price12fr119,price12fr177,price12fr58,price12fr51,price12fr96,price12fr183],[6,5474688,31312916,60738132,14227438,15658408,6454914,1500636,27326754,1475009,1057608,2208948,2744964,35509056,37194758,10079898,51167464]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr93,price12fr176,price12fr14,price12fr119,price12fr177,price12fr58,price12fr51,price12fr189],[6,5474688,82480380,60738132,14227438,15658408,6454914,1500636,10079898,27326754,1475009,1057608,2208948,2744964,35509056,37194758,51167464]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr13,price12fr93,price12fr90,price12fr222,price12fr51,price12fr243,price12fr58,price12fr226,price12fr261,price12fr244,price12fr138,price12fr260],[2,1824896,352536,736316,15657108,2151638,9108918,914988,1796537,33276130,11836352,5116420,15658408,500212,476990,35904452,3359966]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr3,price12fr13,price12fr93,price12fr90,price12fr222,price12fr51,price12fr243,price12fr58,price12fr226,price12fr261,price12fr247,price12fr260],[2,1824896,352536,736316,15657108,35904452,2151638,9108918,914988,1796537,33276130,11836352,5116420,15658408,500212,35427462,3359966]⟩,⟨[price12fr77,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr297,price12fr51,price12fr298],[6,31312916,60738132,14227438,15658408,6454914,1500636,23676962,1824896,2744964,1475009,1057608,2208948,15349260,51167464,37194758,10079898]⟩,⟨[price12fr77,price12fr2,price12fr18,price12fr3,price12fr13,price12fr6,price12fr7,price12fr197,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr297,price12fr299],[6,59307162,88072506,1430970,6454914,1500636,10079898,46975224,23676962,1824896,2744964,(-6354195),1057608,2208948,35509056,82480380,93946548]⟩]
private theorem price12frk9:FQ.allOk 16 price12frc9=true:=by decide +kernel
@[reducible] private noncomputable def price12frc10:List FQ.C:=[⟨[price12fr77,price12fr37,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr297,price12fr51,price12fr138],[6,31312916,14227438,15658408,6454914,1500636,10079898,23676962,1824896,2744964,1475009,1057608,2208948,35509056,51167464,37194758,60738132]⟩,⟨[price12fr77,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr78,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr139,price12fr96,price12fr320],[6,31312916,60738132,14227438,15658408,6454914,1500636,37194758,23676962,1824896,2744964,1475009,1057608,2208948,1685702,10079898,51167464]⟩]
private theorem price12frk10:FQ.allOk 16 price12frc10=true:=by decide +kernel
@[reducible] private noncomputable def price12frc11:List FQ.C:=[⟨[price12fr0,price12fr1,price12fr26,price12fr27,price12fr37,price12fr3,price12fr5,price12fr38,price12fr7,price12fr62,price12fr8,price12fr63,price12fr30,price12fr10,price12fr11,price12fr33,price12fr34,price12fr64],[2,1824896,352536,736316,5455300,476990,2151638,7446668,3359966,10060752,1832112,10060752,8299330,6834232,5654168,(-4619125),914988,250106]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr2,price12fr18,price12fr82,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr83,price12fr79,price12fr16,price12fr84,price12fr80,price12fr85],[30,5288040,11044740,412401900,150188268,77877826,94320632,122304654,129459504,32274570,7503180,50399490,59181760,27373440,197744454,19233957,13724820,153502392]⟩,⟨[price12fr77,price12fr1,price12fr74,price12fr37,price12fr2,price12fr20,price12fr13,price12fr6,price12fr65,price12fr16,price12fr92,price12fr91,price12fr14,price12fr90,price12fr85,price12fr51,price12fr96,price12fr97],[14,12774272,5154212,149301052,78718492,39814238,15061466,3501484,82854464,62245206,43153168,6750129,2467752,6404916,63003816,60320238,23519762,63003816]⟩,⟨[price12fr77,price12fr74,price12fr37,price12fr2,price12fr18,price12fr82,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr83,price12fr91,price12fr14,price12fr90,price12fr85,price12fr98,price12fr99],[30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,(-197744454),(-27373440)]⟩,⟨[price12fr77,price12fr74,price12fr37,price12fr2,price12fr18,price12fr82,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr83,price12fr91,price12fr14,price12fr90,price12fr85,price12fr100,price12fr101],[30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,(-188619974),9124480]⟩,⟨[price12fr77,price12fr74,price12fr37,price12fr2,price12fr18,price12fr82,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr83,price12fr91,price12fr14,price12fr90,price12fr85,price12fr102,price12fr103],[30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,170371014,27373440]⟩,⟨[price12fr77,price12fr74,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr91,price12fr14,price12fr90,price12fr85,price12fr56,price12fr114,price12fr58,price12fr98,price12fr99],[10,3681580,137467300,50062756,40768218,43153168,10758190,2501060,16799830,10986259,1762680,4574940,51167464,(-6232022),(-51167464),59181760,(-65914818),(-9124480)]⟩,⟨[price12fr77,price12fr74,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr91,price12fr14,price12fr90,price12fr85,price12fr56,price12fr114,price12fr58,price12fr100,price12fr101],[30,11044740,412401900,150188268,122304654,129459504,32274570,7503180,50399490,32958777,5288040,13724820,153502392,(-18696066),(-153502392),177545280,(-188619974),9124480]⟩,⟨[price12fr77,price12fr74,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr91,price12fr14,price12fr90,price12fr85,price12fr56,price12fr114,price12fr58,price12fr102,price12fr103],[10,3681580,137467300,50062756,40768218,43153168,10758190,2501060,16799830,10986259,1762680,4574940,51167464,(-6232022),(-51167464),59181760,56790338,9124480]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr2,price12fr3,price12fr13,price12fr115,price12fr41,price12fr78,price12fr83,price12fr79,price12fr86,price12fr87,price12fr88,price12fr116,price12fr117,price12fr90],[2,352536,736316,53601900,49081024,476990,2151638,500212,3359966,3615784,500212,1824896,29160134,7284022,2551482,21660952,3118489,914988]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr8,price12fr78,price12fr16,price12fr118,price12fr14,price12fr119,price12fr123,price12fr121,price12fr124],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,528804,1104474,12791866,1372482,12791866]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr8,price12fr78,price12fr16,price12fr118,price12fr128,price12fr126,price12fr15,price12fr127,price12fr124],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,12791866,528804,1104474,1372482,12791866]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr8,price12fr78,price12fr16,price12fr118,price12fr132,price12fr126,price12fr130,price12fr131,price12fr124],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,12791866,528804,1104474,1372482,12791866]⟩,⟨[price12fr77,price12fr37,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr78,price12fr9,price12fr79,price12fr118,price12fr148,price12fr149,price12fr150,price12fr146,price12fr151,price12fr124],[3,33662941,14035333,5638710,6354195,3227457,750318,5039949,97381,7577249,2737344,1475009,9249999,528804,1104474,6586935,1372482,4378242]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr2,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr83,price12fr16,price12fr167,price12fr168,price12fr169,price12fr170],[30,27373440,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,170371014,127920292,(-153502392),32958777,13724820]⟩,⟨[price12fr77,price12fr1,price12fr40,price12fr2,price12fr3,price12fr13,price12fr6,price12fr7,price12fr168,price12fr93,price12fr176,price12fr14,price12fr119,price12fr177,price12fr58,price12fr51,price12fr184,price12fr183],[2,1824896,15659708,35427462,476990,2151638,500212,3359966,15658408,40425734,(-2118065),352536,736316,914988,11836352,33276130,15658408,43153168]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr18,price12fr19,price12fr20,price12fr4,price12fr13,price12fr7,price12fr115,price12fr16,price12fr168,price12fr176,price12fr14,price12fr119,price12fr177,price12fr58,price12fr190],[2,1824896,134330296,85148590,762860,42355606,42832596,2151638,3359966,500212,97227706,(-53168312),18297809,352536,736316,914988,11836352,53668524]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr3,price12fr13,price12fr6,price12fr7,price12fr168,price12fr93,price12fr176,price12fr14,price12fr119,price12fr177,price12fr58,price12fr56,price12fr114,price12fr189],[2,1824896,27493460,35427462,476990,2151638,500212,3359966,15658408,40425734,(-2118065),352536,736316,914988,11836352,33276130,15658408,43153168]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr65,price12fr16,price12fr168,price12fr176,price12fr14,price12fr119,price12fr177,price12fr96,price12fr97],[10,9124480,137467300,50062756,6232022,40768218,43153168,10758190,2501060,59181760,56790338,(-51167464),10986259,1762680,3681580,4574940,16799830,51167464]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr37,price12fr2,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr83,price12fr16,price12fr167,price12fr168,price12fr194,price12fr15,price12fr195],[30,27373440,5288040,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,170371014,127920292,(-153502392),32958777,11044740,13724820]⟩,⟨[price12fr77,price12fr1,price12fr74,price12fr37,price12fr3,price12fr13,price12fr7,price12fr115,price12fr41,price12fr83,price12fr86,price12fr196,price12fr168,price12fr197,price12fr93,price12fr198,price12fr14,price12fr195],[2,1824896,736316,24791494,476990,2151638,268648,500212,3091318,1884572,3124422,5326176,14594168,7066784,16992550,(-3118489),352536,914988]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr3,price12fr13,price12fr8,price12fr168,price12fr221,price12fr93,price12fr90,price12fr222,price12fr223,price12fr51,price12fr224,price12fr225,price12fr226],[200,182489600,35253600,73631600,386155300,47699000,215163800,708549240,946092220,708549240,5637273200,91498800,3536315,189218444,3327613000,3069935392,139197244,8430109020]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr2,price12fr82,price12fr13,price12fr93,price12fr90,price12fr222,price12fr223,price12fr51,price12fr243,price12fr58,price12fr224,price12fr244,price12fr245],[2,1824896,352536,736316,23160288,35904452,2501060,2151638,9108918,914988,4297597,500212,33276130,1832112,6834232,5643850,476990,45671128]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr13,price12fr168,price12fr93,price12fr90,price12fr223,price12fr51,price12fr243,price12fr58,price12fr224,price12fr246,price12fr226,price12fr244,price12fr138],[1,912448,176268,368158,1734420,1075819,1250530,7055519,457494,250106,16638065,10761780,3417116,2821925,7344664,14240370,238495,17952226]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr3,price12fr13,price12fr168,price12fr93,price12fr90,price12fr223,price12fr51,price12fr243,price12fr58,price12fr224,price12fr246,price12fr226,price12fr247],[1,912448,176268,368158,1734420,17952226,1075819,1250530,7055519,457494,250106,16638065,10761780,3417116,2821925,7344664,14240370,17713731]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr3,price12fr13,price12fr115,price12fr86,price12fr168,price12fr221,price12fr93,price12fr250,price12fr90,price12fr223,price12fr51,price12fr58,price12fr251,price12fr252],[468,427025664,82493424,172297944,111615660,503483292,54430983,62518340,272828773,1333036795,8009291538,1041284756,214107192,43679558,7724096080,2332910788,18939067,3557085617]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr13,price12fr115,price12fr168,price12fr93,price12fr90,price12fr222,price12fr51,price12fr243,price12fr58,price12fr226,price12fr244,price12fr138,price12fr260],[1,912448,176268,368158,8078660,1075819,250106,250106,5054671,457494,1085848,16638065,5417964,2558210,10580370,238495,10198940,1679983]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr3,price12fr13,price12fr115,price12fr168,price12fr93,price12fr90,price12fr222,price12fr51,price12fr243,price12fr58,price12fr226,price12fr247,price12fr260],[1,912448,176268,368158,8078660,10198940,1075819,250106,250106,5054671,457494,1085848,16638065,5417964,2558210,10580370,9960445,1679983]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr2,price12fr82,price12fr13,price12fr115,price12fr16,price12fr168,price12fr90,price12fr222,price12fr51,price12fr58,price12fr244,price12fr260,price12fr245],[2,1824896,352536,736316,26993248,20397880,5417964,2151638,500212,726586,(-4917752),914988,3526187,33276130,5116420,476990,3359966,26578704]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr3,price12fr13,price12fr65,price12fr86,price12fr196,price12fr168,price12fr221,price12fr93,price12fr250,price12fr90,price12fr223,price12fr51,price12fr252,price12fr263],[4,3649792,705072,1472632,953980,4303276,36243864,15485212,3167,5011621,17266127,97292918,14240370,1829976,1000424,51067048,30934591,11287700]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr19,price12fr3,price12fr13,price12fr115,price12fr65,price12fr168,price12fr221,price12fr93,price12fr250,price12fr90,price12fr51,price12fr252,price12fr269],[2,1824896,352536,736316,3460876,1239850,476990,2151638,500212,5116420,500212,4232148,27037934,3118489,914988,32036280,15068076,3359966]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr3,price12fr13,price12fr41,price12fr196,price12fr168,price12fr93,price12fr250,price12fr90,price12fr42,price12fr270,price12fr243,price12fr51,price12fr271,price12fr272],[8,7299584,1410144,2945264,1907960,8606552,23672704,33230680,134399396,172311744,26413701,3659952,10232840,1000424,76743160,133104520,31748804,24703116]⟩]
private theorem price12frk11:FQ.allOk 17 price12frc11=true:=by decide +kernel
@[reducible] private noncomputable def price12frc12:List FQ.C:=[⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr19,price12fr3,price12fr13,price12fr41,price12fr168,price12fr93,price12fr250,price12fr90,price12fr42,price12fr273,price12fr274,price12fr270,price12fr51,price12fr275],[6,5474688,1057608,2208948,15656162,1430970,6454914,17754528,23830536,74987826,13857375,2744964,7674630,7944812,45212596,750318,38959632,36830052]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr2,price12fr82,price12fr3,price12fr13,price12fr41,price12fr168,price12fr93,price12fr90,price12fr222,price12fr42,price12fr270,price12fr51,price12fr245],[2,1824896,352536,736316,27493460,24923010,3417116,476990,2151638,5918176,(-916056),7276806,914988,2025551,2558210,250106,33276130,26578704]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr2,price12fr3,price12fr13,price12fr7,price12fr168,price12fr197,price12fr93,price12fr250,price12fr90,price12fr270,price12fr56,price12fr114,price12fr58],[2,1824896,352536,736316,27493460,7203874,476990,2151638,3359966,7943512,17719136,24995942,4619125,914988,250106,(-37600414),5442452,11836352]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr2,price12fr82,price12fr3,price12fr13,price12fr41,price12fr168,price12fr93,price12fr90,price12fr222,price12fr42,price12fr279,price12fr51,price12fr245],[1,912448,176268,368158,18748850,17463625,458028,238495,1075819,2959088,(-1708558),1137343,457494,1950673,1279105,125053,19139125,17040942]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr3,price12fr13,price12fr41,price12fr86,price12fr196,price12fr168,price12fr93,price12fr250,price12fr90,price12fr42,price12fr284,price12fr285,price12fr286],[6,5474688,1057608,2208948,39499670,1430970,6454914,17754528,98467782,56838532,157516080,115004786,21360555,2744964,7674630,20502696,1360608,1500636]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr19,price12fr3,price12fr13,price12fr41,price12fr86,price12fr196,price12fr168,price12fr93,price12fr250,price12fr90,price12fr42,price12fr284,price12fr285,price12fr286],[6,5474688,1057608,2208948,39499670,1430970,6454914,17754528,58968112,56838532,157516080,115004786,21360555,2744964,7674630,20502696,1360608,1500636]⟩,⟨[price12fr77,price12fr1,price12fr73,price12fr74,price12fr37,price12fr19,price12fr3,price12fr13,price12fr7,price12fr115,price12fr41,price12fr83,price12fr196,price12fr168,price12fr197,price12fr93,price12fr90,price12fr287],[2,1824896,352536,736316,21667072,3124422,476990,2151638,268648,500212,3091318,1884572,5326176,14594168,7066784,16992550,914988,3118489]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr2,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr83,price12fr167,price12fr168,price12fr98,price12fr99,price12fr177,price12fr288],[30,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,(-153502392),(-197744454),(-27373440),13724820,32958777]⟩,⟨[price12fr77,price12fr74,price12fr37,price12fr2,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr83,price12fr167,price12fr168,price12fr98,price12fr99,price12fr177,price12fr289,price12fr14],[30,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,(-153502392),(-197744454),(-27373440),13724820,32958777,5288040]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr19,price12fr3,price12fr13,price12fr7,price12fr115,price12fr41,price12fr83,price12fr196,price12fr168,price12fr197,price12fr98,price12fr99,price12fr177,price12fr290],[2,352536,736316,21667072,3124422,476990,2151638,268648,500212,3091318,1884572,5326176,14594168,7066784,15167654,(-1824896),914988,3118489]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr2,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr41,price12fr83,price12fr167,price12fr168,price12fr100,price12fr101,price12fr177,price12fr291],[30,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,(-153502392),(-188619974),9124480,13724820,32958777]⟩,⟨[price12fr77,price12fr2,price12fr20,price12fr4,price12fr13,price12fr6,price12fr168,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr297,price12fr51,price12fr184,price12fr96],[30,397629408,39824274,46979124,32274570,7503180,93938748,306262306,9124480,13724820,(-8281413),5288040,11044740,177545280,412401900,311225454,93938748,50399490]⟩,⟨[price12fr77,price12fr37,price12fr2,price12fr3,price12fr13,price12fr6,price12fr7,price12fr168,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr51,price12fr184,price12fr300],[6,82480380,106282386,1430970,6454914,1500636,10079898,46975224,117627410,1824896,2744964,(-6354195),1057608,2208948,35509056,99828390,46975224,129459504]⟩,⟨[price12fr77,price12fr2,price12fr3,price12fr13,price12fr6,price12fr7,price12fr168,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr297,price12fr51,price12fr190,price12fr301],[6,106290186,1430970,6454914,1500636,10079898,(-3900),23669162,1824896,2744964,(-6354195),1057608,2208948,35509056,82488180,99832290,3900,46983024]⟩,⟨[price12fr77,price12fr2,price12fr3,price12fr4,price12fr13,price12fr6,price12fr7,price12fr168,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr51,price12fr311,price12fr274],[15,53766081,707958,2869467,16137285,3751590,25199745,5729184,70650773,4562240,6862410,(-14450754),2644020,5522370,88772640,134992632,97371291,103100475]⟩,⟨[price12fr77,price12fr37,price12fr2,price12fr3,price12fr13,price12fr6,price12fr7,price12fr168,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr51,price12fr311,price12fr316],[6,82480380,106282386,1430970,6454914,1500636,10079898,(-17754528),(-11832094),1824896,2744964,9828243,1057608,2208948,35509056,99828390,17754528,64729752]⟩,⟨[price12fr77,price12fr2,price12fr3,price12fr13,price12fr7,price12fr115,price12fr86,price12fr168,price12fr100,price12fr101,price12fr177,price12fr296,price12fr14,price12fr119,price12fr58,price12fr56,price12fr114,price12fr320],[6,138255150,1430970,6454914,10079898,1500636,78492480,64982856,153642674,1824896,2744964,(-9355467),1057608,2208948,35509056,21335910,63482220,159472224]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr19,price12fr3,price12fr13,price12fr7,price12fr115,price12fr41,price12fr83,price12fr196,price12fr168,price12fr197,price12fr100,price12fr101,price12fr177,price12fr321],[6,1057608,2208948,65001216,9373266,1430970,6454914,805944,1500636,9273954,5653716,15978528,43782504,21200352,47327858,1824896,2744964,9355467]⟩,⟨[price12fr77,price12fr73,price12fr74,price12fr37,price12fr2,price12fr20,price12fr13,price12fr6,price12fr7,price12fr41,price12fr83,price12fr79,price12fr196,price12fr167,price12fr168,price12fr197,price12fr103,price12fr177],[42,7403256,15462636,449094614,205041630,167900670,45184398,10504452,9589341,60969945,42207834,7572782,39309316,88958730,(-13238616),75188994,30750034,19214748]⟩]
private theorem price12frk12:FQ.allOk 17 price12frc12=true:=by decide +kernel
@[reducible] private noncomputable def price12frc13:List FQ.C:=[⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr18,price12fr82,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr83,price12fr16,price12fr118,price12fr14,price12fr119,price12fr120,price12fr121,price12fr122],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,2644020,5522370,19187799,6862410,19187799]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr18,price12fr82,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr83,price12fr16,price12fr118,price12fr125,price12fr126,price12fr15,price12fr127,price12fr122],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,19187799,2644020,5522370,6862410,19187799]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr2,price12fr18,price12fr82,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr83,price12fr16,price12fr118,price12fr129,price12fr126,price12fr130,price12fr131,price12fr122],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,19187799,2644020,5522370,6862410,19187799]⟩,⟨[price12fr77,price12fr37,price12fr2,price12fr18,price12fr82,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr83,price12fr79,price12fr118,price12fr14,price12fr119,price12fr145,price12fr146,price12fr147,price12fr122],[15,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,13686720,32958777,2644020,59391,5462979,98872227,6862410,19187799]⟩,⟨[price12fr77,price12fr1,price12fr37,price12fr18,price12fr20,price12fr4,price12fr13,price12fr6,price12fr7,price12fr186,price12fr16,price12fr168,price12fr176,price12fr14,price12fr119,price12fr177,price12fr58,price12fr187,price12fr188],[6,5474688,82480380,43789418,34473482,35904452,6454914,1500636,10079898,60738132,94149510,(-60738132),11598031,1057608,2208948,2744964,35509056,60738132,50062756]⟩]
private theorem price12frk13:FQ.allOk 18 price12frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At1024x65_0:Rules53 .p 1024 ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price12frk8 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price12frk8 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (5019) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1 z0x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 un ez ezr erz az hz.hw z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price12frk8 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price12frk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price12frk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie gr her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 16 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (512) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 17 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 3 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 4 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (1025) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 price12frk2 0 hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (512) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 0 h.q.he.2 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 6 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 7 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 8 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price12frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price12frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price12frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 20 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 21 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 22 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 24 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price12frk13 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (1023) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (511) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 2 h.q.he.2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 price12frk4 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 5 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (819) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 6 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d1x0 d2x0
      ·rcases step53 r (818) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (613) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 price12frk3 0 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 25 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 wax3 d0x0 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 price12frk6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d1x0 d4x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (409) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 3 h.q.he.2 d1x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 26 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 wax3 d0x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (409) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 3 h.q.he.2 d1x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 4 ay d3x1 d4x0
        ·rcases step53 r (820) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 price12frk13 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ya hg high.eq wax0 wax1 wax2 wax3 d0x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 27 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 wax3 d0x0 d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 16 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 wax3 d0x0 d3x2
      ·rcases step53 r (820) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 price12frk2 1 hg high.eq wax0 d2x1 d2x3 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 20 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 price12frk3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 T (760) with d4x0|d4x0
         ·rcases step53 p (3351) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 price12frk7 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d0x1 d2x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 5 ay d6x0 d7x0
            ·rcases step53 k (1108) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz un high.eq high.w5 g0x0 wax1 eq7 d0x1 d1x0 d4x0 d5x0 d8x0
          ·rcases step53 w (1366) with d6x0|d6x0
           ·rcases step53 k (1108) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d2x0 d6x0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (3406) with d10x0|d10x0
               ·rcases step53 k (1109) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 price12frk4 1 h.q.he.1 lm high.eq g0x0 wax0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 price12frk6 1 h.q.he.1 un high.eq g0x0 eq7 d0x1 d4x0 d6x0 d10x0 d11x0
               ·rcases step53 k (1109) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 price12frk4 1 h.q.he.1 lm high.eq g0x0 wax0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz high.eq g0x0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz high.eq g0x0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0
           ·rcases splitGap53 h.q.hp (by decide) (341) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 price12frk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 lm high.eq g0x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 25 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d3x0 d5x0 d7x0
         ·rcases step53 k (1108) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0
          ·rcases step53 p (3355) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 10 h.q.he.1 h.pay.floor high.eq high.w5 g0x0 wax0 d5x0 d6x0 d8x0
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 6 d3x0 d4x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz h.pay.floor high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0 d5x0 d7x0 d8x0 d9x0
            ·rcases splitGap53 h.modT (by decide) (190) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 6 d3x0 d4x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0 d5x0 d7x0 d8x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 6 d3x0 d4x0 d9x0
              ·rcases step53 k (1109) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 price12frk4 1 h.q.he.1 lm high.eq g0x0 wax0 d8x0 d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.floor hg high.eq wax1 eq7 d1x0 d3x0 d7x0 d9x0 d10x0
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 6 d3x0 d4x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz g0x0 wax1 eq7 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0
            ·rcases splitGap53 h.modT (by decide) (190) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 6 d3x0 d4x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz g0x0 wax1 eq7 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0 d8x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 price12frk3 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x2 d4x0
         ·rcases step53 T (760) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (189) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 29 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz um ie lm high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d4x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 7 d3x0 d5x0 d6x0
          ·rcases splitGap53 h.modT (by decide) (189) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 8 um d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 d1x0 d4x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 price12frk0 0 d0x0 d1x4
     ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price12frk3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (1109) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk11 31 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x0 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 d0x0 d0x3 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x3 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (1109) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 11 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 d0x0 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price12frk3 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 8 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (1023) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price12frk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 9 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 30 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 11 ζ h.q.hi h.b0 h.so h.cz h.pay.pos high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (2048) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk9 31 ζ h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 12 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d4x0 d6x0
        ·rcases step53 w (4096) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 13 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 price12frk6 2 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d2x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 price12frk4 3 h.q.hv.1 ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 price12frk4 3 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 14 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price12frk1 4 ay d4x1 d5x0
        ·rcases step53 k (2048) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 price12frk5 12 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d4x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk10 0 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 15 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d4x1 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (1024) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 price12frk4 4 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 16 ζ h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d3x1 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1024) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price12frk3 5 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price12frk10 1 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price12frk12 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At1024x65

section UnitLocalP64At256x65
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def price13fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18324967 (.sub (.v 0) (.v 1))) (.mul 17589418 (.v 1))) (.mul (-16520460) (.v 2))) (.mul 4260859 (.v 3))) (.mul 9389746 (.sub (.v 4) (.v 5)))) (.mul (-13650004) (.v 6))) (.mul (-3550398) (.sub (.v 7) (.v 5)))) (.mul 862866 (.v 8))) (.mul 248347 (.v 9))) (.mul 1969607 (.v 10))) (.mul 1175326 (.v 11))) (.mul 198474 (.v 12))) (.mul 290045 (.v 13))) (.mul 477100 (.v 14))) (.k 0)
private noncomputable def price13fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def price13fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def price13fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def price13fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def price13fr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def price13fr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def price13fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def price13fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def price13fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price13fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def price13fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def price13fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def price13fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def price13fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def price13fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def price13fr16:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def price13fr17:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def price13fr18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def price13fr19:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def price13fr20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def price13fr21:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def price13fr22:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def price13fr23:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def price13fr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def price13fr25:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def price13fr26:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def price13fr27:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def price13fr28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def price13fr29:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def price13fr30:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def price13fr31:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def price13fr32:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def price13fr33:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def price13fr34:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def price13fr35:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def price13fr36:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def price13fr37:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def price13fr38:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def price13fr39:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def price13fr40:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def price13fr41:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def price13fr42:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def price13fr43:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def price13fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def price13fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def price13fr46:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def price13fr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def price13fr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def price13fr49:FQ.R:=.le (.v 9) (.k 1179)
private noncomputable def price13fr50:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def price13fr51:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def price13fr52:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def price13fr53:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def price13fr54:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def price13fr55:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def price13fr56:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def price13fr57:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def price13fr58:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def price13fr59:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def price13fr60:FQ.R:=.le (.add (.k 1179) (.k 1)) (.v 9)
private noncomputable def price13fr61:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def price13fr62:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def price13fr63:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def price13fr64:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def price13fr65:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price13fr66:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def price13fr67:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def price13fr68:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def price13fr69:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def price13fr70:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def price13fr71:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def price13fr72:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def price13fr73:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def price13fr74:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18324967 (.sub (.v 0) (.v 1))) (.mul 17589418 (.v 1))) (.mul (-16520460) (.v 2))) (.mul 4260859 (.v 3))) (.mul 9389746 (.sub (.v 4) (.v 5)))) (.mul (-13650004) (.v 6))) (.mul (-3550398) (.sub (.v 7) (.v 5)))) (.mul 862866 (.v 8))) (.mul 50 (.v 6))) (.mul 248347 (.v 9))) (.mul 1969607 (.v 10))) (.mul (-4526584) (.v 11))) (.mul 1175326 (.v 12))) (.mul 198474 (.v 13))) (.mul 290045 (.v 14))) (.mul 477100 (.v 15))) (.k 0)
private noncomputable def price13fr75:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def price13fr76:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def price13fr77:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def price13fr78:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def price13fr79:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def price13fr80:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def price13fr81:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def price13fr82:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def price13fr83:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def price13fr84:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def price13fr85:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def price13fr86:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def price13fr87:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def price13fr88:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def price13fr89:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def price13fr90:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def price13fr91:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def price13fr92:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def price13fr93:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def price13fr94:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def price13fr95:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def price13fr96:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def price13fr97:FQ.R:=.le (.mul 4 (.k 256)) (.v 11)
private noncomputable def price13fr98:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def price13fr99:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def price13fr100:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 256))
private noncomputable def price13fr101:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 1))
private noncomputable def price13fr102:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def price13fr103:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def price13fr104:FQ.R:=.le (.v 1) (.k 257)
private noncomputable def price13fr105:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def price13fr106:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 0)
private noncomputable def price13fr107:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 128))
private noncomputable def price13fr108:FQ.R:=.le (.mul 2 (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price13fr109:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def price13fr110:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def price13fr111:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def price13fr112:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def price13fr113:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def price13fr114:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price13fr115:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def price13fr116:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def price13fr117:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def price13fr118:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def price13fr119:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def price13fr120:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def price13fr121:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def price13fr122:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def price13fr123:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def price13fr124:FQ.R:=.le (.mul 1 (.k 256)) (.v 15)
private noncomputable def price13fr125:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def price13fr126:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def price13fr127:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def price13fr128:FQ.R:=.le (.mul 6 (.k 256)) (.v 15)
private noncomputable def price13fr129:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def price13fr130:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def price13fr131:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def price13fr132:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def price13fr133:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def price13fr134:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def price13fr135:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def price13fr136:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def price13fr137:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def price13fr138:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def price13fr139:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def price13fr140:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def price13fr141:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def price13fr142:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price13fr143:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def price13fr144:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 14)
private noncomputable def price13fr145:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def price13fr146:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def price13fr147:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def price13fr148:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def price13fr149:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 14)
private noncomputable def price13fr150:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def price13fr151:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def price13fr152:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def price13fr153:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def price13fr154:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def price13fr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def price13fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def price13fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 256))
private noncomputable def price13fr158:FQ.R:=.le (.v 4) (.k 255)
private noncomputable def price13fr159:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 0)
private noncomputable def price13fr160:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 127))
private noncomputable def price13fr161:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def price13fr162:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def price13fr163:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 256))
private noncomputable def price13fr164:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def price13fr165:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def price13fr166:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def price13fr167:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def price13fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def price13fr169:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def price13fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def price13fr171:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def price13fr172:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def price13fr173:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def price13fr174:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def price13fr175:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def price13fr176:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def price13fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def price13fr178:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def price13fr179:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def price13fr180:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def price13fr181:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def price13fr182:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 0)
private noncomputable def price13fr183:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 89))
private noncomputable def price13fr184:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price13fr185:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def price13fr186:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def price13fr187:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def price13fr188:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def price13fr189:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def price13fr190:FQ.R:=.le (.v 4) (.k 180)
private noncomputable def price13fr191:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def price13fr192:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def price13fr193:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def price13fr194:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 256))
private noncomputable def price13fr195:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def price13fr196:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def price13fr197:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def price13fr198:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def price13fr199:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price13fr200:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def price13fr201:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def price13fr202:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def price13fr203:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def price13fr204:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def price13fr205:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def price13fr206:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def price13fr207:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def price13fr208:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def price13fr209:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def price13fr210:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def price13fr211:FQ.R:=.le (.v 1) (.k 277)
private noncomputable def price13fr212:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def price13fr213:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def price13fr214:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price13fr215:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def price13fr216:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def price13fr217:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def price13fr218:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def price13fr219:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def price13fr220:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def price13fr221:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def price13fr222:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def price13fr223:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def price13fr224:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price13fr225:FQ.R:=.le (.v 2) (.k 277)
private noncomputable def price13fr226:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 256))
private noncomputable def price13fr227:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def price13fr228:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def price13fr229:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price13fr230:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def price13fr231:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def price13fr232:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def price13fr233:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def price13fr234:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def price13fr235:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price13fr236:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def price13fr237:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def price13fr238:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price13fr239:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def price13fr240:FQ.R:=.eq (.v 4) (.mul 3 (.k 256))
private noncomputable def price13fr241:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 255))
private noncomputable def price13fr242:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def price13fr243:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def price13fr244:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 256))
private noncomputable def price13fr245:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price13fr246:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def price13fr247:FQ.R:=.le (.v 4) (.k 512)
private noncomputable def price13fr248:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 4)
private noncomputable def price13fr249:FQ.R:=.le (.v 7) (.k 1024)
private noncomputable def price13fr250:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def price13fr251:FQ.R:=.eq (.v 7) (.mul 3 (.k 256))
private noncomputable def price13fr252:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 256))
private noncomputable def price13fr253:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def price13fr254:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def price13fr255:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def price13fr256:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 6)
private noncomputable def price13fr257:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def price13fr258:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def price13fr259:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def price13fr260:FQ.R:=.eq (.v 6) (.mul 3 (.k 256))
private noncomputable def price13fr261:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 256))
private noncomputable def price13fr262:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def price13fr263:FQ.R:=.le (.v 3) (.k 512)
private noncomputable def price13fr264:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 3)
private noncomputable def price13fr265:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def price13fr266:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 256))
private noncomputable def price13fr267:FQ.R:=.le (.mul 2 (.add (.k 256) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price13fr268:FQ.R:=.eq (.v 5) (.mul 3 (.k 256))
private noncomputable def price13fr269:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def price13fr270:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def price13fr271:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1804296850 (.sub (.v 0) (.v 1))) (.mul 1768336785 (.v 1))) (.mul (-1660918710) (.v 2))) (.mul 422333818 (.v 3))) (.mul 949996320 (.sub (.v 4) (.v 5)))) (.mul (-1372323118) (.v 6))) (.mul (-378379284) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 24967287 (.v 9))) (.mul 165928115 (.v 10))) (.mul 15000010000 (.v 11))) (.mul 14414262 (.v 12))) (.mul 33294267 (.v 13))) (.mul 46554255 (.v 14))) (.k 0)
private noncomputable def price13fr272:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def price13fr273:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def price13fr274:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def price13fr275:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1804296850 (.sub (.v 0) (.v 1))) (.mul 1768336785 (.v 1))) (.mul (-1660918710) (.v 2))) (.mul 422333818 (.v 3))) (.mul 949996320 (.sub (.v 4) (.v 5)))) (.mul (-1372323118) (.v 6))) (.mul (-378379284) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 1975028977 (.v 6))) (.mul 24967287 (.v 9))) (.mul 165928115 (.v 10))) (.mul (-436857381) (.v 11))) (.mul 15000010000 (.v 12))) (.mul 14414262 (.v 13))) (.mul 33294267 (.v 14))) (.mul 46554255 (.v 15))) (.k 0)
private noncomputable def price13fr276:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price13fr277:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def price13fr278:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 4 (.k 256))
private noncomputable def price13fr279:FQ.R:=.le (.v 4) (.k 204)
private noncomputable def price13fr280:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 102))
private noncomputable def price13fr281:FQ.R:=.le (.add (.k 204) (.k 1)) (.v 4)
private noncomputable def price13fr282:FQ.R:=.le (.mul 2 (.add (.k 102) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price13fr283:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def price13fr284:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def price13fr285:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def price13fr286:FQ.R:=.le (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))))
private noncomputable def price13fr287:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def price13fr288:FQ.R:=.eq (.v 9) (.k 256)
private noncomputable def price13fr289:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def price13fr290:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 18 (.v 8))) (.mul 10 (.v 4))) (.v 7)
private noncomputable def price13fr291:FQ.R:=.le (.v 8) (.k 191)
private noncomputable def price13fr292:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 85))
private noncomputable def price13fr293:FQ.R:=.le (.v 7) (.k 793)
private noncomputable def price13fr294:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def price13fr295:FQ.R:=.le (.v 2) (.k 276)
private noncomputable def price13fr296:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def price13fr297:FQ.R:=.le (.add (.mul 3 (.sub (.v 9) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 8))))
private noncomputable def price13fr298:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def price13fr299:FQ.R:=.eq (.v 8) (.k 256)
private noncomputable def price13fr300:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5)))
private noncomputable def price13fr301:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 18 (.v 7))) (.mul 10 (.v 3))) (.v 6)
private noncomputable def price13fr302:FQ.R:=.le (.v 7) (.k 191)
private noncomputable def price13fr303:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 85))
private noncomputable def price13fr304:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 2)
private noncomputable def price13fr305:FQ.R:=.le (.v 6) (.k 848)
private noncomputable def price13fr306:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def price13fr307:FQ.R:=.le (.v 10) (.k 191)
private noncomputable def price13fr308:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def price13fr309:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def price13fr310:FQ.R:=.le (.add (.k 276) (.k 1)) (.v 3)
private noncomputable def price13fr311:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def price13fr312:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def price13fr313:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def price13fr314:FQ.R:=.le (.v 7) (.k 816)
private noncomputable def price13fr315:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 47))
private noncomputable def price13fr316:FQ.R:=.le (.v 1) (.k 191)
private noncomputable def price13fr317:FQ.R:=.le (.mul 4 (.add (.k 47) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def price13fr318:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def price13fr319:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def price13fr320:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def price13fr321:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def price13fr322:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def price13fr323:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def price13fr324:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 47))
private noncomputable def price13fr325:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price13fr326:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def price13fr327:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def price13fr328:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def price13fr329:FQ.R:=.le (.v 2) (.k 172)
private noncomputable def price13fr330:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def price13fr331:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 3)
private noncomputable def price13fr332:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def price13fr333:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def price13fr334:FQ.R:=.le (.v 9) (.k 823)
private noncomputable def price13fr335:FQ.R:=.le (.add (.k 823) (.k 1)) (.v 9)
private noncomputable def price13fr336:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def price13fr337:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def price13fr338:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def price13fr339:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 7 (.k 256))
private noncomputable def price13fr340:FQ.R:=.le (.add (.k 276) (.k 1)) (.v 1)
private noncomputable def price13fr341:FQ.R:=.le (.v 5) (.k 795)
private noncomputable def price13fr342:FQ.R:=.le (.v 10) (.k 192)
private noncomputable def price13fr343:FQ.R:=.le (.add (.k 192) (.k 1)) (.v 1)
private noncomputable def price13fr344:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 48))
private noncomputable def price13fr345:FQ.R:=.le (.mul 4 (.add (.k 48) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def price13fr346:FQ.R:=.le (.v 7) (.k 192)
private noncomputable def price13fr347:FQ.R:=.le (.v 6) (.k 830)
private noncomputable def price13fr348:FQ.R:=.le (.add (.k 191) (.k 1)) (.v 10)
private noncomputable def price13fr349:FQ.R:=.le (.add (.k 795) (.k 1)) (.v 9)
private noncomputable def price13fr350:FQ.R:=.le (.add (.k 191) (.k 1)) (.v 0)
private noncomputable def price13fr351:FQ.R:=.le (.v 9) (.k 816)
private noncomputable def price13fr352:FQ.R:=.le (.add (.k 816) (.k 1)) (.v 9)
private noncomputable def price13fr353:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def price13fr354:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def price13fr355:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def price13fr356:FQ.R:=.le (.add (.k 191) (.k 1)) (.v 1)
private noncomputable def price13fr357:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 47))
private noncomputable def price13fr358:FQ.R:=.le (.mul 4 (.add (.k 47) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def price13fr359:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 7 (.k 256))
private noncomputable def price13fr360:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def price13fr361:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 0)
private noncomputable def price13fr362:FQ.R:=.le (.v 1) (.k 172)
private noncomputable def price13fr363:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def price13fr364:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def price13fr365:FQ.R:=.le (.v 9) (.k 2109)
private noncomputable def price13fr366:FQ.R:=.le (.add (.k 2109) (.k 1)) (.v 9)
private noncomputable def price13fr367:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
@[reducible] private noncomputable def price13frc0:List FQ.C:=[⟨[price13fr140,price13fr133],[1,1]⟩,⟨[price13fr350,price13fr133],[1,1]⟩,⟨[price13fr133,price13fr140],[1,1]⟩]
private theorem price13frk0:FQ.allOk 1 price13frc0=true:=by decide +kernel
@[reducible] private noncomputable def price13frc1:List FQ.C:=[⟨[price13fr105,price13fr106,price13fr107],[1,1,1]⟩,⟨[price13fr105,price13fr140,price13fr141],[1,1,1]⟩,⟨[price13fr105,price13fr159,price13fr160],[1,1,1]⟩,⟨[price13fr105,price13fr182,price13fr183],[1,1,1]⟩,⟨[price13fr187,price13fr140,price13fr141],[1,1,1]⟩,⟨[price13fr133,price13fr242,price13fr243],[2,1,1]⟩,⟨[price13fr2,price13fr316,price13fr317],[2,1,1]⟩,⟨[price13fr133,price13fr343,price13fr344],[2,1,1]⟩,⟨[price13fr355,price13fr356,price13fr357],[2,1,1]⟩]
private theorem price13frk1:FQ.allOk 2 price13frc1=true:=by decide +kernel
@[reducible] private noncomputable def price13frc2:List FQ.C:=[⟨[price13fr99,price13fr100,price13fr101,price13fr102,price13fr103,price13fr104],[12,1,6,(-6),2,10]⟩,⟨[price13fr99,price13fr193,price13fr194,price13fr102,price13fr103,price13fr195],[12,(-6),1,(-6),2,10]⟩,⟨[price13fr99,price13fr193,price13fr359,price13fr360,price13fr361,price13fr362],[8,(-4),1,4,4,8]⟩]
private theorem price13frk2:FQ.allOk 5 price13frc2=true:=by decide +kernel
@[reducible] private noncomputable def price13frc3:List FQ.C:=[⟨[price13fr18,price13fr19,price13fr20,price13fr151,price13fr172,price13fr175,price13fr176],[28,12,4,4,(-1),4,12]⟩,⟨[price13fr201,price13fr20,price13fr202,price13fr8,price13fr203,price13fr204,price13fr205],[5,3,3,3,4,1,6]⟩,⟨[price13fr201,price13fr2,price13fr228,price13fr229,price13fr230,price13fr231],[2,1,1,1,(-3),1]⟩,⟨[price13fr201,price13fr20,price13fr202,price13fr8,price13fr204,price13fr240,price13fr241],[5,3,3,3,1,(-4),6]⟩,⟨[price13fr201,price13fr20,price13fr202,price13fr204,price13fr240,price13fr265,price13fr266],[5,3,3,1,(-4),3,6]⟩,⟨[price13fr20,price13fr202,price13fr8,price13fr203,price13fr257,price13fr204,price13fr284],[3,2,3,4,1,1,6]⟩,⟨[price13fr201,price13fr20,price13fr202,price13fr203,price13fr204,price13fr306,price13fr265],[5,3,3,4,1,6,3]⟩]
private theorem price13frk3:FQ.allOk 6 price13frc3=true:=by decide +kernel
@[reducible] private noncomputable def price13frc4:List FQ.C:=[⟨[price13fr18,price13fr19,price13fr20,price13fr21,price13fr161,price13fr162,price13fr163,price13fr164],[14,4,2,2,2,6,1,2]⟩,⟨[price13fr41,price13fr206,price13fr207,price13fr208,price13fr209,price13fr210,price13fr211,price13fr133],[4,8,28,24,9,8,36,24]⟩,⟨[price13fr20,price13fr257,price13fr206,price13fr207,price13fr38,price13fr258],[3,3,1,2,1,2]⟩,⟨[price13fr201,price13fr202,price13fr207,price13fr228,price13fr268,price13fr230,price13fr269,price13fr266],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[price13fr206,price13fr207,price13fr208,price13fr209,price13fr306,price13fr304,price13fr133,price13fr211],[4,12,8,3,4,4,12,12]⟩,⟨[price13fr20,price13fr326,price13fr203,price13fr257,price13fr204,price13fr327,price13fr328,price13fr329],[3,3,4,3,1,2,3,8]⟩,⟨[price13fr20,price13fr294,price13fr330,price13fr222,price13fr223,price13fr225,price13fr331,price13fr313],[20,20,4,16,5,20,4,12]⟩,⟨[price13fr20,price13fr202,price13fr41,price13fr363,price13fr206,price13fr207,price13fr210,price13fr284],[3,3,5,6,1,(-1),1,9]⟩,⟨[price13fr201,price13fr202,price13fr363,price13fr207,price13fr228,price13fr306,price13fr230,price13fr269],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem price13frk4:FQ.allOk 7 price13frc4=true:=by decide +kernel
@[reducible] private noncomputable def price13frc5:List FQ.C:=[⟨[price13fr8,price13fr18,price13fr19,price13fr20,price13fr21,price13fr22,price13fr23,price13fr24,price13fr25],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[price13fr18,price13fr19,price13fr51,price13fr20,price13fr151,price13fr152,price13fr153,price13fr154,price13fr155],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[price13fr18,price13fr19,price13fr51,price13fr20,price13fr151,price13fr152,price13fr153,price13fr154,price13fr156],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[price13fr18,price13fr19,price13fr51,price13fr20,price13fr151,price13fr152,price13fr154,price13fr157,price13fr158],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[price13fr18,price13fr19,price13fr20,price13fr151,price13fr152,price13fr153,price13fr154,price13fr157,price13fr165],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[price13fr18,price13fr51,price13fr20,price13fr151,price13fr152,price13fr154,price13fr172,price13fr173,price13fr133],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[price13fr18,price13fr19,price13fr51,price13fr20,price13fr151,price13fr152,price13fr154,price13fr172,price13fr174],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[price13fr18,price13fr19,price13fr20,price13fr151,price13fr152,price13fr154,price13fr172,price13fr173,price13fr165],[14,6,2,2,12,(-6),1,10,6]⟩,⟨[price13fr219,price13fr220,price13fr221,price13fr222,price13fr223,price13fr224,price13fr215,price13fr225],[14,4,12,8,3,6,6,12]⟩,⟨[price13fr18,price13fr20,price13fr151,price13fr154,price13fr260,price13fr261,price13fr262,price13fr263,price13fr133],[32,8,8,(-4),(-8),(-1),4,20,24]⟩,⟨[price13fr8,price13fr18,price13fr19,price13fr20,price13fr21,price13fr22,price13fr23,price13fr274,price13fr25],[1,51,43,2,2,1,4,1,1]⟩,⟨[price13fr18,price13fr19,price13fr51,price13fr20,price13fr151,price13fr152,price13fr154,price13fr278,price13fr279],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[price13fr18,price13fr19,price13fr51,price13fr20,price13fr151,price13fr152,price13fr154,price13fr172,price13fr176],[56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[price13fr20,price13fr202,price13fr294,price13fr220,price13fr221,price13fr222,price13fr223,price13fr295],[12,8,4,4,12,8,3,12]⟩,⟨[price13fr336,price13fr337,price13fr338,price13fr222,price13fr339,price13fr306,price13fr340,price13fr341,price13fr133],[3,3,1,10,1,5,28,3,98]⟩]
private theorem price13frk5:FQ.allOk 8 price13frc5=true:=by decide +kernel
@[reducible] private noncomputable def price13frc6:List FQ.C:=[⟨[price13fr18,price13fr19,price13fr20,price13fr151,price13fr180,price13fr152,price13fr154,price13fr172,price13fr173,price13fr181],[14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[price13fr18,price13fr20,price13fr21,price13fr250,price13fr251,price13fr252,price13fr253,price13fr254,price13fr255,price13fr256],[5,2,2,13,26,1,9,13,3,19]⟩,⟨[price13fr20,price13fr318,price13fr294,price13fr220,price13fr221,price13fr222,price13fr223,price13fr319,price13fr225,price13fr320],[3,1,3,1,4,4,1,2,4,1]⟩]
private theorem price13frk6:FQ.allOk 9 price13frc6=true:=by decide +kernel
@[reducible] private noncomputable def price13frc7:List FQ.C:=[⟨[price13fr296,price13fr297,price13fr298,price13fr299,price13fr300,price13fr301,price13fr302,price13fr303,price13fr304,price13fr133,price13fr305],[30,55,180,140,30,3,54,70,40,165,3]⟩,⟨[price13fr296,price13fr297,price13fr298,price13fr299,price13fr300,price13fr301,price13fr303,price13fr304,price13fr133,price13fr346,price13fr347],[30,55,180,140,30,3,70,40,165,54,3]⟩]
private theorem price13frk7:FQ.allOk 10 price13frc7=true:=by decide +kernel
@[reducible] private noncomputable def price13frc8:List FQ.C:=[⟨[price13fr20,price13fr202,price13fr28,price13fr285,price13fr286,price13fr287,price13fr288,price13fr289,price13fr290,price13fr291,price13fr292,price13fr293],[165,125,30,40,55,180,140,30,3,54,30,3]⟩,⟨[price13fr20,price13fr202,price13fr285,price13fr287,price13fr311,price13fr288,price13fr289,price13fr290,price13fr312,price13fr313,price13fr314,price13fr315],[55,27,28,5,11,54,10,1,1,26,1,18]⟩]
private theorem price13frk8:FQ.allOk 11 price13frc8=true:=by decide +kernel
@[reducible] private noncomputable def price13frc9:List FQ.C:=[⟨[price13fr0,price13fr1,price13fr2,price13fr3,price13fr4,price13fr5,price13fr6,price13fr7,price13fr8,price13fr9,price13fr10,price13fr11,price13fr12,price13fr13,price13fr14,price13fr15],[2,1725732,8776173,1470497,601,2350652,496694,3939214,899148,10780750,898547,15620711,(-8520516),396948,580090,954200]⟩,⟨[price13fr0,price13fr1,price13fr2,price13fr3,price13fr4,price13fr6,price13fr7,price13fr8,price13fr9,price13fr10,price13fr11,price13fr12,price13fr13,price13fr14,price13fr16,price13fr17],[2,1725732,8776173,1470497,601,496694,3939214,899148,10780750,898547,15620711,(-8520516),396948,580090,2350652,954200]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr2,price13fr3,price13fr4,price13fr5,price13fr6,price13fr7,price13fr42,price13fr67,price13fr31,price13fr68,price13fr69,price13fr70,price13fr71],[2,1725732,396948,35177634,35870,1435228,2350652,496694,3758281,180933,11316830,27300008,13113924,4694873,580090,954200]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr2,price13fr3,price13fr4,price13fr6,price13fr7,price13fr42,price13fr67,price13fr31,price13fr68,price13fr69,price13fr16,price13fr17],[2,1725732,396948,580090,35177634,35870,1435228,496694,3758281,180933,11316830,27300008,13113924,4694873,2350652,954200]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr2,price13fr3,price13fr4,price13fr5,price13fr6,price13fr7,price13fr42,price13fr67,price13fr31,price13fr68,price13fr72,price13fr73],[2,1725732,396948,580090,35177634,35870,1435228,2350652,496694,3758281,180933,11316830,27300008,13113924,3740673,954200]⟩,⟨[price13fr271,price13fr1,price13fr2,price13fr3,price13fr4,price13fr5,price13fr6,price13fr7,price13fr8,price13fr9,price13fr10,price13fr11,price13fr12,price13fr13,price13fr14,price13fr15],[1,15000000020,425756410,35956555,3510,15000010000,24967287,165928115,29753273,541870783,29749763,800702572,(-422326798),14414262,33294267,46554255]⟩,⟨[price13fr271,price13fr1,price13fr2,price13fr3,price13fr4,price13fr6,price13fr7,price13fr8,price13fr9,price13fr10,price13fr11,price13fr12,price13fr13,price13fr14,price13fr16,price13fr17],[1,15000000020,425756410,35956555,3510,24967287,165928115,29753273,541870783,29749763,800702572,(-422326798),14414262,33294267,15000010000,46554255]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr38,price13fr2,price13fr20,price13fr4,price13fr5,price13fr6,price13fr42,price13fr67,price13fr31,price13fr68,price13fr69,price13fr70,price13fr71],[3,45000000060,43242786,1378022408,3473894786,453072101,560952296,45000030000,74901861,497784345,719282418,2738946946,2275803404,712497240,99882801,139662765]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr38,price13fr2,price13fr20,price13fr4,price13fr6,price13fr42,price13fr67,price13fr31,price13fr68,price13fr69,price13fr16,price13fr17],[3,45000000060,43242786,99882801,1378022408,3473894786,453072101,560952296,74901861,497784345,719282418,2738946946,2275803404,712497240,45000030000,139662765]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr38,price13fr2,price13fr20,price13fr4,price13fr5,price13fr6,price13fr42,price13fr67,price13fr31,price13fr68,price13fr72,price13fr73],[3,45000000060,43242786,99882801,1378022408,3473894786,453072101,560952296,45000030000,74901861,497784345,719282418,2738946946,2275803404,572834475,139662765]⟩]
private theorem price13frk9:FQ.allOk 15 price13frc9=true:=by decide +kernel
@[reducible] private noncomputable def price13frc10:List FQ.C:=[⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr18,price13fr28,price13fr29,price13fr3,price13fr5,price13fr30,price13fr31,price13fr10,price13fr11,price13fr32,price13fr33,price13fr34,price13fr35],[36,31063176,7145064,10441620,239275034,26014942,24697348,26479764,42311736,5001278,99393998,85412194,281896604,295676824,(-87742427),17175600,3939214]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr18,price13fr29,price13fr3,price13fr5,price13fr36,price13fr31,price13fr10,price13fr11,price13fr32,price13fr33,price13fr34,price13fr37,price13fr35],[108,93189528,21435192,31324860,685800330,26096368,79439292,126935208,108011012,418212666,94220064,877673102,975077854,(-283232393),51526800,5001278,11817642]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr38,price13fr2,price13fr3,price13fr5,price13fr39,price13fr7,price13fr8,price13fr31,price13fr10,price13fr33,price13fr34,price13fr37,price13fr40],[3,2588598,595422,870135,214531,24488709,2206647,3525978,34609386,5908821,2617224,29426112,10067634,(-15262762),1431300,248347,38334591]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr41,price13fr2,price13fr18,price13fr28,price13fr3,price13fr5,price13fr39,price13fr42,price13fr11,price13fr33,price13fr34,price13fr43,price13fr44],[4,3451464,793896,1160180,8930122,3350676,46077616,3489632,2942196,4701304,4966940,11678696,61046668,(-9227799),1908400,3800268,496694]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr38,price13fr2,price13fr18,price13fr3,price13fr5,price13fr39,price13fr7,price13fr8,price13fr10,price13fr11,price13fr33,price13fr34,price13fr45],[4,3451464,793896,1160180,7448006,13284556,23255240,2942196,4701304,14900820,7878428,23357392,23357392,21311148,(-9227799),1908400,496694]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr18,price13fr29,price13fr3,price13fr5,price13fr7,price13fr42,price13fr9,price13fr10,price13fr11,price13fr33,price13fr34,price13fr46,price13fr47],[4,3451464,793896,1160180,31459516,4808,2942196,4701304,492688,7385740,3345868,2620022,46150656,(-9227799),1908400,7448006,496694]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr3,price13fr5,price13fr39,price13fr42,price13fr31,price13fr33,price13fr34,price13fr43,price13fr48,price13fr49,price13fr50,price13fr51,price13fr52],[348,300277368,69068952,100935660,255971052,409013448,6281464390,1016046552,4261919002,(-1347259513),166030800,330623316,97656478,108888200,1487201078,3141071244,1531053850]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr38,price13fr2,price13fr3,price13fr5,price13fr39,price13fr42,price13fr11,price13fr33,price13fr34,price13fr43,price13fr48,price13fr50,price13fr53],[4,3451464,793896,1160180,50673158,1605860,2942196,4701304,46447276,11678696,1443388,(-9227799),1908400,3800268,496694,63195064,6711756]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr38,price13fr3,price13fr5,price13fr39,price13fr7,price13fr42,price13fr9,price13fr31,price13fr33,price13fr34,price13fr48,price13fr50,price13fr54],[4,3451464,793896,1160180,32143750,2942196,4701304,39735520,3633182,4245246,14866900,5105896,(-9227799),1908400,496694,60975944,1443388]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr2,price13fr3,price13fr5,price13fr7,price13fr33,price13fr34,price13fr48,price13fr49,price13fr55,price13fr56,price13fr57,price13fr58,price13fr59],[60,51771960,11908440,17402700,727292286,44132940,70519560,118176420,(-142025455),28626000,7811257,721694,991227600,624900560,350360880,779943955,1443936860]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr2,price13fr18,price13fr3,price13fr5,price13fr39,price13fr7,price13fr8,price13fr10,price13fr11,price13fr33,price13fr34,price13fr48,price13fr60],[300,258859800,59542200,87013500,2933299252,3233840360,220664700,352597800,192320,590882100,1751708240,1751756320,2343232860,(-319588465),143130000,2404,74499292]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr38,price13fr2,price13fr3,price13fr5,price13fr39,price13fr7,price13fr8,price13fr31,price13fr10,price13fr11,price13fr33,price13fr34,price13fr61],[4,3451464,793896,1160180,10835486,19830956,2942196,4701304,34768580,7878428,3489632,16480280,13423512,11377268,(-9227799),1908400,496694]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr18,price13fr3,price13fr30,price13fr62,price13fr63,price13fr31,price13fr10,price13fr11,price13fr64,price13fr32,price13fr33,price13fr16,price13fr17],[24,20708784,4763376,6961080,67601696,17653176,51507,120049800,1969607,191004442,21864918,114679229,51507,191482429,(-45364238),28207824,11450400]⟩,⟨[price13fr0,price13fr1,price13fr26,price13fr27,price13fr18,price13fr3,price13fr5,price13fr30,price13fr62,price13fr63,price13fr31,price13fr10,price13fr11,price13fr64,price13fr32,price13fr65,price13fr66],[24,20708784,4763376,6961080,67601696,17653176,28207824,51507,120049800,1969607,191004442,21864918,114679229,51507,191482429,45364238,11450400]⟩,⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr2,price13fr19,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr75,price13fr67,price13fr76,price13fr16,price13fr77,price13fr78],[1,198474,290045,13649954,10030747,6998383,906449,1641998,1175326,248347,1969607,2954085,2885263,862866,11298974,477100,7481346]⟩,⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr2,price13fr19,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr75,price13fr76,price13fr16,price13fr83,price13fr84,price13fr78],[12,2381688,3480540,163799448,28040548,3193232,22418440,31245028,14103912,2980164,23635284,70072176,10354392,158669792,2839937,5725200,101317204]⟩,⟨[price13fr74,price13fr71,price13fr38,price13fr2,price13fr19,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr75,price13fr76,price13fr16,price13fr85,price13fr14,price13fr84,price13fr78],[12,3480540,163799448,28040548,3193232,22418440,31245028,14103912,2980164,23635284,70072176,10354392,158669792,2839937,2381688,5725200,101317204]⟩,⟨[price13fr74,price13fr1,price13fr71,price13fr2,price13fr20,price13fr13,price13fr6,price13fr7,price13fr86,price13fr87,price13fr85,price13fr14,price13fr84,price13fr50,price13fr88,price13fr57,price13fr89],[1,862866,290045,2703755,3169754,1175326,248347,1969607,3905303,9744651,(-1065052),198474,477100,899248,4526584,5839348,7809955]⟩,⟨[price13fr74,price13fr1,price13fr71,price13fr38,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr87,price13fr85,price13fr14,price13fr84,price13fr50,price13fr88,price13fr57,price13fr90],[2,1725732,580090,15621212,35178836,1471098,2350652,496694,3939214,11678696,1775199,396948,954200,33040920,9053168,11678696,15622514]⟩,⟨[price13fr74,price13fr1,price13fr71,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr85,price13fr14,price13fr84,price13fr55,price13fr57,price13fr88,price13fr108],[12,10354392,3480540,62482244,126164520,22418440,31245028,14103912,2980164,23635284,2839937,2381688,5725200,73265408,70072176,54319008,101317204]⟩,⟨[price13fr74,price13fr1,price13fr18,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr8,price13fr9,price13fr115,price13fr88,price13fr130,price13fr131,price13fr128,price13fr132,price13fr133],[1,862866,14721964,7075057,7810606,1175326,248347,1969607,7810606,13649954,(-4260208),4526584,198474,290045,477100,15620561,18756805]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr134,price13fr135,price13fr88,price13fr130,price13fr131,price13fr128,price13fr50,price13fr57,price13fr136],[6,5177196,31241122,8369283,12782577,7051956,1490082,11817642,50658602,2839937,27159504,1190844,1740270,2862600,36632704,35036088,63082260]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr3,price13fr13,price13fr6,price13fr67,price13fr115,price13fr88,price13fr130,price13fr131,price13fr128,price13fr50,price13fr132,price13fr137,price13fr91,price13fr138],[1,862866,13649954,735549,1175326,248347,11750070,3550398,4526584,198474,290045,477100,16520460,3938813,5910722,1969607,5839348]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr9,price13fr115,price13fr88,price13fr130,price13fr131,price13fr128,price13fr50,price13fr139],[1,862866,7810606,11750070,735549,1175326,248347,1969607,5839348,3550398,4526584,198474,290045,477100,16520460,7811257]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr135,price13fr88,price13fr130,price13fr131,price13fr128,price13fr55,price13fr57,price13fr142],[6,5177196,31241122,63082260,8369283,12782577,7051956,1490082,11817642,2839937,27159504,1190844,1740270,2862600,36632704,35036088,50658602]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr38,price13fr19,price13fr3,price13fr13,price13fr6,price13fr7,price13fr88,price13fr177,price13fr15,price13fr178,price13fr136,price13fr175,price13fr57,price13fr179],[2,1725732,396948,27299908,33040920,1471098,2350652,496694,3939214,9053168,1775199,580090,954200,68219756,11678696,11678696,15622514]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr88,price13fr177,price13fr15,price13fr178,price13fr50,price13fr57,price13fr91,price13fr184],[12,10354392,2381688,62482244,126164520,22418440,31245028,14103912,2980164,54319008,2839937,3480540,5725200,73265408,70072176,23635284,101317204]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr88,price13fr177,price13fr15,price13fr178,price13fr50,price13fr57,price13fr191],[12,10354392,2381688,163799448,126164520,22418440,31245028,14103912,2980164,23635284,54319008,2839937,3480540,5725200,73265408,70072176,101317204]⟩,⟨[price13fr74,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr245,price13fr50,price13fr57,price13fr246],[12,62482244,126164520,22418440,31245028,14103912,2980164,47416080,3451464,5725200,2839937,2381688,3480540,101317204,73265408,22801608,23635284]⟩,⟨[price13fr74,price13fr2,price13fr18,price13fr3,price13fr13,price13fr6,price13fr7,price13fr197,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr245,price13fr57,price13fr247],[4,39112644,58898272,2942196,4701304,993388,7878428,31245028,15805360,1150488,1908400,(-4260859),793896,1160180,54599816,23357392,62487452]⟩,⟨[price13fr74,price13fr38,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr245,price13fr50,price13fr57,price13fr136],[12,62482244,22418440,31245028,14103912,2980164,23635284,47416080,3451464,5725200,2839937,2381688,3480540,101317204,73265408,70072176,126164520]⟩,⟨[price13fr74,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr62,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr50,price13fr91,price13fr267],[12,62482244,126164520,22418440,31245028,14103912,2980164,70072176,47416080,3451464,5725200,2839937,2381688,3480540,73265408,23635284,101317204]⟩]
private theorem price13frk10:FQ.allOk 16 price13frc10=true:=by decide +kernel
@[reducible] private noncomputable def price13frc11:List FQ.C:=[⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr41,price13fr18,price13fr19,price13fr28,price13fr3,price13fr5,price13fr30,price13fr10,price13fr11,price13fr64,price13fr33,price13fr34,price13fr35],[18,270000000360,259456716,599296806,6270292347,34549664709,4728231799,3747946647,647281170,270000180000,283483051,4314912749,25544072096,1113123626,(-4126749433),837976590,165928115]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr18,price13fr3,price13fr5,price13fr134,price13fr31,price13fr10,price13fr11,price13fr64,price13fr32,price13fr33,price13fr34,price13fr37,price13fr35],[54,810000001080,778370148,1797890418,20839830389,1941843510,810000540000,4440246717,20988288621,12944738247,31825837807,6741167490,44806378481,(-13514180503),2513929770,283483051,497784345]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr2,price13fr3,price13fr5,price13fr39,price13fr7,price13fr8,price13fr75,price13fr31,price13fr10,price13fr33,price13fr34,price13fr37,price13fr40],[1,15000000020,14414262,33294267,827895288,35960065,15000010000,1175222407,165928115,80534867,8263571,1008766807,321944166,(-513822455),46554255,8322429,1300058842]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr2,price13fr18,price13fr3,price13fr5,price13fr39,price13fr42,price13fr10,price13fr11,price13fr32,price13fr33,price13fr34,price13fr43,price13fr44],[2,30000000040,28828524,66588534,137602702,1418436442,71920130,30000020000,249672870,427074444,144542592,2475267209,624196215,(-460839779),93108510,95218214,24967287]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr2,price13fr18,price13fr3,price13fr5,price13fr7,price13fr42,price13fr10,price13fr11,price13fr64,price13fr33,price13fr34,price13fr46,price13fr47],[2,30000000040,28828524,66588534,137574622,1917782182,71920130,30000020000,29632261,302223969,269393067,2350416734,28080,(-460839779),93108510,374495265,24967287]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr3,price13fr5,price13fr39,price13fr42,price13fr31,price13fr33,price13fr34,price13fr43,price13fr48,price13fr49,price13fr50,price13fr51,price13fr52],[174,2610000003480,2508081588,5793202458,6257051310,2610001740000,315752308726,49730682132,214239274192,(-67461417763),8100440370,20859190122,4908989668,5473671398,74760581348,155215300332,76966864714]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr38,price13fr2,price13fr3,price13fr5,price13fr39,price13fr42,price13fr11,price13fr33,price13fr34,price13fr43,price13fr48,price13fr50,price13fr53],[2,30000000040,28828524,66588534,2516420817,65331406,71920130,30000020000,2319327126,571617036,103388984,(-460839779),93108510,239760806,24967287,3115059452,321944166]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr38,price13fr3,price13fr5,price13fr39,price13fr7,price13fr42,price13fr9,price13fr31,price13fr33,price13fr34,price13fr48,price13fr50,price13fr54],[2,30000000040,28828524,66588534,1615919725,71920130,30000020000,1997382960,133877852,197978378,747277316,256612760,(-460839779),93108510,24967287,3065224660,103388984]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr2,price13fr3,price13fr5,price13fr7,price13fr33,price13fr34,price13fr48,price13fr49,price13fr55,price13fr56,price13fr57,price13fr58,price13fr59],[30,450000000600,432427860,998828010,36235128408,1078801950,450000300000,4977843450,(-7171069145),1396627650,400356551,51694492,49827561300,32028524080,17148511080,39167910785,73198428220]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr2,price13fr18,price13fr3,price13fr5,price13fr39,price13fr7,price13fr8,price13fr10,price13fr11,price13fr33,price13fr34,price13fr48,price13fr60],[10,150000000200,144142620,332942670,9676178798,10837265900,359600650,150000100000,74880,1659281150,5716132920,5716151640,8007074860,(-1055843905),465542550,936,249670998]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr38,price13fr2,price13fr3,price13fr5,price13fr39,price13fr7,price13fr8,price13fr31,price13fr10,price13fr11,price13fr33,price13fr34,price13fr61],[2,30000000040,28828524,66588534,544595437,966194010,71920130,30000020000,1747710090,331856230,144542592,828591308,643888332,602734724,(-460839779),93108510,24967287]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr18,price13fr3,price13fr30,price13fr62,price13fr63,price13fr31,price13fr10,price13fr11,price13fr64,price13fr32,price13fr33,price13fr16,price13fr17],[24,360000000480,345942288,799062408,8993509856,863041560,101430543,8589424488,165928115,16813089682,3560260878,12460973729,101430543,17726133049,(-4396145144),360000240000,1117302120]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr18,price13fr3,price13fr5,price13fr30,price13fr134,price13fr31,price13fr10,price13fr11,price13fr64,price13fr32,price13fr65,price13fr66,price13fr35],[18,270000000360,259456716,599296806,5056723123,647281170,270000180000,283483051,3747946647,4728231799,4314912749,10797601303,1113123626,14746470793,4126749433,837976590,165928115]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr18,price13fr3,price13fr5,price13fr7,price13fr134,price13fr31,price13fr10,price13fr11,price13fr64,price13fr32,price13fr65,price13fr66,price13fr37],[2,30000000040,28828524,66588534,1245047972,71920130,30000020000,331856230,72271296,611415908,571617036,1406117706,249672870,694654238,377615489,93108510,16644858]⟩,⟨[price13fr275,price13fr70,price13fr71,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr42,price13fr75,price13fr67,price13fr76,price13fr16,price13fr111,price13fr77,price13fr78],[2,28828524,66588534,1685020614,312404398,384324528,30000020000,49934574,274029299,57826931,579127590,448452620,30000000040,32181402478,1205411718,93108510,1527558600]⟩,⟨[price13fr275,price13fr70,price13fr71,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr42,price13fr75,price13fr76,price13fr16,price13fr111,price13fr112,price13fr83,price13fr84],[6,86485572,199765602,1494992546,8142745096,1385665814,1601426204,90000060000,149803722,995568690,1438564836,90000000120,92409984254,2121242608,5031128420,167212375,279325530]⟩,⟨[price13fr275,price13fr71,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr42,price13fr75,price13fr76,price13fr16,price13fr111,price13fr85,price13fr14,price13fr84,price13fr78],[6,199765602,1494992546,3111616676,1385665814,1601426204,90000060000,149803722,995568690,1438564836,90000000120,97441112674,2121242608,167212375,86485572,279325530,5031128420]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr8,price13fr276,price13fr135,price13fr147,price13fr88,price13fr130,price13fr131,price13fr128],[3,45000000060,1808117577,1385138895,525620532,633500727,45000030000,74901861,497784345,1536373590,1625612349,167212375,889951861,1310572143,43242786,99882801,139662765]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr111,price13fr88,price13fr170,price13fr14,price13fr116,price13fr171,price13fr282,price13fr57],[6,90000000120,5087556130,9581309932,1385665814,1601426204,90000060000,149803722,995568690,3559807444,2621144286,167212375,86485572,199765602,279325530,5031128420,3429702216]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr111,price13fr88,price13fr177,price13fr15,price13fr178,price13fr184,price13fr57,price13fr91],[6,90000000120,86485572,5087556130,9581309932,1385665814,1601426204,90000060000,149803722,3559807444,2621144286,167212375,199765602,279325530,5031128420,3429702216,995568690]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr13,price13fr111,price13fr88,price13fr84,price13fr226,price13fr348,price13fr309,price13fr50,price13fr57,price13fr310,price13fr349,price13fr215,price13fr136],[1,15000000020,14414262,33294267,15000010000,602705859,436857381,46554255,94594821,165928115,571617036,1058212851,571617036,800713102,24967287,35960065,2407002709]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr3,price13fr13,price13fr88,price13fr84,price13fr226,price13fr348,price13fr308,price13fr309,price13fr50,price13fr57,price13fr310,price13fr349,price13fr216],[1,15000000020,14414262,33294267,1804296850,15000010000,436857381,46554255,94594821,165928115,602705859,1174322895,1660918710,571617036,800713102,24967287,1768336785]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr18,price13fr3,price13fr13,price13fr111,price13fr321,price13fr88,price13fr199,price13fr84,price13fr348,price13fr325,price13fr57,price13fr352,price13fr322],[1,15000000020,14414262,33294267,3927393705,35960065,15000010000,5588312415,1471329840,6322176741,1744567479,46554255,165928115,2042946876,571617036,24967287,6555936098]⟩]
private theorem price13frk11:FQ.allOk 16 price13frc11=true:=by decide +kernel
@[reducible] private noncomputable def price13frc12:List FQ.C:=[⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr76,price13fr16,price13fr81,price13fr77,price13fr82],[60,11908440,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,51771960,388080144,36232287,28626000,303951612]⟩,⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr76,price13fr16,price13fr83,price13fr84,price13fr82],[60,11908440,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,51771960,388080144,64858287,28626000,303951612]⟩,⟨[price13fr74,price13fr1,price13fr71,price13fr38,price13fr2,price13fr20,price13fr13,price13fr6,price13fr62,price13fr16,price13fr86,price13fr85,price13fr14,price13fr84,price13fr82,price13fr50,price13fr91,price13fr92],[28,24160248,8121260,296351264,169709284,65252076,32909128,6953716,163501744,122604840,85847448,13097711,5557272,13358800,124674596,119183088,55148996,124674596]⟩,⟨[price13fr74,price13fr71,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr85,price13fr14,price13fr84,price13fr82,price13fr93,price13fr94],[60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,(-388080144),(-51771960)]⟩,⟨[price13fr74,price13fr71,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr85,price13fr14,price13fr84,price13fr82,price13fr95,price13fr96],[60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,(-370822824),17257320]⟩,⟨[price13fr74,price13fr71,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr85,price13fr14,price13fr84,price13fr82,price13fr97,price13fr98],[60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,336308184,51771960]⟩,⟨[price13fr74,price13fr71,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr85,price13fr14,price13fr84,price13fr82,price13fr55,price13fr109,price13fr57,price13fr93,price13fr94],[20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,(-12980592),(-101317204),116786960,(-129360048),(-17257320)]⟩,⟨[price13fr74,price13fr71,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr85,price13fr14,price13fr84,price13fr82,price13fr55,price13fr109,price13fr57,price13fr95,price13fr96],[20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,(-12980592),(-101317204),116786960,(-123607608),5752440]⟩,⟨[price13fr74,price13fr71,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr85,price13fr14,price13fr84,price13fr82,price13fr55,price13fr109,price13fr57,price13fr97,price13fr98],[20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,(-12980592),(-101317204),116786960,112102728,17257320]⟩,⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr2,price13fr3,price13fr13,price13fr7,price13fr110,price13fr75,price13fr80,price13fr76,price13fr111,price13fr112,price13fr87,price13fr113,price13fr114,price13fr84],[4,793896,1160180,93588684,84273868,2942196,4701304,7878428,993388,20377228,993388,3451464,44711224,14654872,4728968,43165684,6247635,1908400]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr8,price13fr75,price13fr16,price13fr115,price13fr14,price13fr116,price13fr120,price13fr118,price13fr121],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,1190844,1740270,25329301,2862600,25329301]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr8,price13fr75,price13fr16,price13fr115,price13fr125,price13fr123,price13fr15,price13fr124,price13fr121],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,25329301,1190844,1740270,2862600,25329301]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr8,price13fr75,price13fr16,price13fr115,price13fr129,price13fr123,price13fr127,price13fr128,price13fr121],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,25329301,1190844,1740270,2862600,25329301]⟩,⟨[price13fr74,price13fr38,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr42,price13fr9,price13fr76,price13fr115,price13fr147,price13fr148,price13fr149,price13fr145,price13fr150,price13fr121],[6,66870102,30740010,11209220,15622514,7051956,1490082,1814409,10003233,15029622,5177196,5679874,18316352,1190844,1740270,12642948,2862600,8656314]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr2,price13fr18,price13fr20,price13fr13,price13fr6,price13fr7,price13fr42,price13fr80,price13fr16,price13fr166,price13fr167,price13fr168,price13fr169],[20,17257320,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,112102728,85847448,(-101317204),21619429,9542000]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr18,price13fr20,price13fr13,price13fr6,price13fr7,price13fr42,price13fr80,price13fr16,price13fr166,price13fr167,price13fr170,price13fr14,price13fr116,price13fr171],[20,17257320,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,112102728,85847448,(-101317204),21619429,3969480,5800900,9542000]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr167,price13fr88,price13fr177,price13fr15,price13fr178,price13fr185,price13fr50,price13fr57,price13fr186,price13fr184],[4,3451464,793896,70357672,2942196,4701304,993388,7878428,31245028,80596392,(-4260859),1160180,1908400,31247632,66081840,23357392,31245028,54599816]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr38,price13fr2,price13fr18,price13fr20,price13fr4,price13fr13,price13fr7,price13fr110,price13fr16,price13fr167,price13fr177,price13fr15,price13fr178,price13fr57,price13fr192],[4,3451464,793896,266174716,332544,167288128,81971332,84913528,4701304,7878428,993388,192475176,(-105290756),36209129,1160180,1908400,23357392,106284144]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr38,price13fr2,price13fr18,price13fr20,price13fr4,price13fr13,price13fr6,price13fr62,price13fr16,price13fr167,price13fr177,price13fr15,price13fr178,price13fr91,price13fr92],[20,17257320,3969480,272999080,108956996,12980592,71136468,85847448,23506520,4966940,116786960,112102728,(-101317204),21619429,5800900,9542000,39392140,101317204]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr38,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr167,price13fr88,price13fr177,price13fr15,price13fr178,price13fr55,price13fr109,price13fr57,price13fr191],[4,3451464,793896,54599816,70357672,2942196,4701304,993388,7878428,31245028,80596392,(-4260859),1160180,1908400,66081840,31245028,23357392,85847448]⟩,⟨[price13fr74,price13fr1,price13fr71,price13fr38,price13fr3,price13fr13,price13fr7,price13fr110,price13fr42,price13fr80,price13fr111,price13fr196,price13fr167,price13fr197,price13fr88,price13fr198,price13fr14,price13fr178],[12,10354392,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,101882696,(-18742905),2381688,5725200]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr3,price13fr13,price13fr110,price13fr75,price13fr80,price13fr111,price13fr196,price13fr167,price13fr197,price13fr88,price13fr199,price13fr84,price13fr200],[324,279568584,64305576,93974580,3696416070,238317876,380805624,45011502,655204074,294071806,966341656,1470234550,4338907976,859252876,4263490968,789681843,154580400,35452926]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr13,price13fr42,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr212,price13fr213,price13fr214,price13fr50,price13fr215,price13fr136],[4,3451464,793896,1160180,41176304,4701304,11678696,28039864,74186064,9227799,1908400,3800268,23072924,496694,36496436,66081840,2942196,52438720]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr3,price13fr13,price13fr42,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr212,price13fr213,price13fr214,price13fr50,price13fr216],[4,3451464,793896,1160180,41176304,52438720,4701304,11678696,28039864,74186064,9227799,1908400,3800268,23072924,496694,36496436,66081840,49496524]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr2,price13fr79,price13fr3,price13fr13,price13fr42,price13fr167,price13fr88,price13fr84,price13fr43,price13fr217,price13fr213,price13fr50,price13fr218],[6,5177196,1190844,1740270,50006908,42351970,18040838,4413294,7051956,17518044,5355980,37871464,2862600,5700402,15946408,745041,83176352,55366794]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr2,price13fr3,price13fr13,price13fr7,price13fr167,price13fr197,price13fr88,price13fr199,price13fr84,price13fr213,price13fr55,price13fr109,price13fr57],[12,10354392,2381688,3480540,163799448,42774364,8826588,14103912,23635284,47623156,105715208,149565320,27683397,5725200,1490082,(-224615312),32722336,70072176]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr2,price13fr79,price13fr3,price13fr13,price13fr42,price13fr167,price13fr88,price13fr84,price13fr226,price13fr43,price13fr227,price13fr50,price13fr218],[4,3451464,793896,1160180,74467576,69364284,1744816,2942196,4701304,11678696,(-6711756),4682824,1908400,7711807,3800268,496694,76015720,67758424]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr3,price13fr13,price13fr42,price13fr111,price13fr196,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr232,price13fr233,price13fr234],[12,10354392,2381688,3480540,78439592,8826588,14103912,35036088,195395548,112728392,312815460,229036360,42584217,5725200,11400804,40270536,2849972,2980164]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr71,price13fr38,price13fr3,price13fr13,price13fr7,price13fr110,price13fr42,price13fr80,price13fr111,price13fr196,price13fr167,price13fr197,price13fr88,price13fr84,price13fr235],[12,10354392,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,101882696,5725200,18742905]⟩,⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr2,price13fr18,price13fr20,price13fr13,price13fr6,price13fr7,price13fr42,price13fr80,price13fr166,price13fr167,price13fr93,price13fr94,price13fr171,price13fr236],[20,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,(-101317204),(-129360048),(-17257320),9542000,21619429]⟩,⟨[price13fr74,price13fr71,price13fr38,price13fr2,price13fr18,price13fr20,price13fr13,price13fr6,price13fr7,price13fr42,price13fr80,price13fr166,price13fr167,price13fr93,price13fr94,price13fr171,price13fr237,price13fr14],[20,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,(-101317204),(-129360048),(-17257320),9542000,21619429,3969480]⟩,⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr3,price13fr13,price13fr7,price13fr110,price13fr42,price13fr80,price13fr111,price13fr196,price13fr167,price13fr197,price13fr93,price13fr94,price13fr171,price13fr238],[12,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,91528304,(-10354392),5725200,18742905]⟩]
private theorem price13frk12:FQ.allOk 17 price13frc12=true:=by decide +kernel
@[reducible] private noncomputable def price13frc13:List FQ.C:=[⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr2,price13fr18,price13fr20,price13fr13,price13fr6,price13fr7,price13fr42,price13fr80,price13fr166,price13fr167,price13fr95,price13fr96,price13fr171,price13fr239],[20,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,(-101317204),(-123607608),5752440,9542000,21619429]⟩,⟨[price13fr74,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr167,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr245,price13fr50,price13fr57,price13fr186,price13fr91],[20,272756444,16536652,31247632,23506520,4966940,62482244,203991288,5752440,9542000,(-5680479),3969480,5800900,272999080,205418672,116786960,62482244,39392140]⟩,⟨[price13fr74,price13fr38,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr167,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr50,price13fr57,price13fr186,price13fr248],[4,54599816,70357672,2942196,4701304,993388,7878428,31245028,78295416,1150488,1908400,(-4260859),793896,1160180,66081840,23357392,31245028,85847448]⟩,⟨[price13fr74,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr167,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr245,price13fr50,price13fr57,price13fr192,price13fr249],[4,70362880,2942196,4701304,993388,7878428,(-2604),15800152,1150488,1908400,(-4260859),793896,1160180,54605024,66084444,23357392,2604,31250236]⟩,⟨[price13fr74,price13fr2,price13fr3,price13fr4,price13fr13,price13fr6,price13fr7,price13fr167,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr50,price13fr57,price13fr259,price13fr217],[20,70893832,10763256,3947724,23506520,4966940,39392140,7882428,94791656,5752440,9542000,(-19330433),3969480,5800900,178118764,116786960,128617112,136499540]⟩,⟨[price13fr74,price13fr38,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr167,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr50,price13fr57,price13fr259,price13fr264],[1,13649954,17589418,735549,1175326,248347,1969607,(-2919674),(-1888008),287622,477100,1617518,198474,290045,16520460,5839348,2919674,10730931]⟩,⟨[price13fr74,price13fr2,price13fr3,price13fr13,price13fr7,price13fr110,price13fr111,price13fr167,price13fr95,price13fr96,price13fr171,price13fr244,price13fr14,price13fr116,price13fr55,price13fr109,price13fr57,price13fr267],[4,91671424,2942196,4701304,7878428,993388,52108780,43165684,102136728,1150488,1908400,(-6247635),793896,1160180,13973060,42172296,23357392,105715208]⟩,⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr3,price13fr13,price13fr7,price13fr110,price13fr42,price13fr80,price13fr111,price13fr196,price13fr167,price13fr197,price13fr95,price13fr96,price13fr171,price13fr270],[12,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,94979768,3451464,5725200,18742905]⟩,⟨[price13fr74,price13fr70,price13fr71,price13fr38,price13fr2,price13fr20,price13fr13,price13fr6,price13fr7,price13fr42,price13fr80,price13fr76,price13fr196,price13fr166,price13fr167,price13fr197,price13fr98,price13fr171],[42,8335908,12181890,445017724,221598150,148063020,49363692,10430574,21629574,61093920,41021592,6721876,38802305,89478039,(-14092716),73731393,29518496,20038200]⟩,⟨[price13fr271,price13fr1,price13fr26,price13fr27,price13fr38,price13fr18,price13fr3,price13fr5,price13fr7,price13fr272,price13fr8,price13fr273,price13fr31,price13fr10,price13fr11,price13fr33,price13fr34,price13fr45],[2,30000000040,28828524,66588534,262425097,1280861820,71920130,30000020000,331856230,749018610,1143234072,749018610,112070168,1143234072,1102080464,(-460839779),93108510,24967287]⟩,⟨[price13fr275,price13fr70,price13fr71,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr76,price13fr16,price13fr81,price13fr77,price13fr82],[2,28828524,66588534,1205411718,1000941812,536109788,625147660,797297166,869217296,30000020000,49934574,331856230,381078024,30000000040,31138736646,130333229,93108510,1006225684]⟩,⟨[price13fr275,price13fr71,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr8,price13fr80,price13fr76,price13fr16,price13fr112,price13fr85,price13fr14,price13fr84,price13fr82],[14,466119738,8437882026,10490365028,4419822714,4923263624,210000140000,349542018,2322993610,2676783828,3559807444,210000000280,216809899074,5806287240,983463449,201799668,651759570,3559807444]⟩,⟨[price13fr275,price13fr70,price13fr71,price13fr2,price13fr19,price13fr3,price13fr13,price13fr110,price13fr42,price13fr75,price13fr80,price13fr76,price13fr16,price13fr111,price13fr87,price13fr113,price13fr114,price13fr84],[2,28828524,66588534,4930886732,743342888,71920130,30000020000,49934574,331856230,329717890,49934574,30000000040,29126285278,2198842068,943495776,2200641092,311036057,93108510]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr42,price13fr75,price13fr16,price13fr111,price13fr135,price13fr14,price13fr116,price13fr120,price13fr118,price13fr121],[3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,43242786,99882801,1257782105,139662765,1257782105]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr42,price13fr75,price13fr16,price13fr111,price13fr135,price13fr125,price13fr123,price13fr15,price13fr124,price13fr121],[3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,1257782105,43242786,99882801,139662765,1257782105]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr20,price13fr4,price13fr13,price13fr6,price13fr42,price13fr75,price13fr16,price13fr111,price13fr135,price13fr129,price13fr123,price13fr127,price13fr128,price13fr121],[3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,1257782105,43242786,99882801,139662765,1257782105]⟩,⟨[price13fr275,price13fr41,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr67,price13fr276,price13fr76,price13fr111,price13fr135,price13fr147,price13fr148,price13fr149,price13fr145,price13fr150,price13fr121],[1,129228415,1084825440,35960065,15000010000,24967287,165928115,422333818,74641609,15000000020,473477444,126126428,341467777,14414262,33294267,15126410795,46554255,140817039]⟩,⟨[price13fr275,price13fr1,price13fr71,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr111,price13fr277,price13fr167,price13fr85,price13fr14,price13fr84],[6,90000000120,199765602,14049978638,2978619745,4598245028,4814005418,90000060000,149803722,995568690,1143234072,5622563348,3616235154,5515883825,(-4121853817),1773501982,86485572,279325530]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr167,price13fr168,price13fr169],[2,30000000040,28828524,66588534,1205411718,1000941812,536109788,625147660,797297166,869217296,30000020000,49934574,331856230,381078024,1138736606,(-1006225684),223441739,93108510]⟩,⟨[price13fr275,price13fr1,price13fr2,price13fr18,price13fr20,price13fr13,price13fr6,price13fr42,price13fr80,price13fr16,price13fr166,price13fr167,price13fr170,price13fr14,price13fr116,price13fr171,price13fr280,price13fr281],[6,90000000120,258180652,1081609800,5068039834,90000060000,149803722,995568690,479521612,3621699162,2641900112,(-3121421724),687449329,86485572,199765602,279325530,6258135266,6086894146]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr18,price13fr20,price13fr4,price13fr13,price13fr6,price13fr62,price13fr16,price13fr167,price13fr170,price13fr14,price13fr116,price13fr171,price13fr91,price13fr92],[2,30000000040,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,1143234072,1138736606,(-1006225684),223441739,28828524,66588534,93108510,331856230,1006225684]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr18,price13fr79,price13fr20,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr166,price13fr167,price13fr177,price13fr15,price13fr178,price13fr283,price13fr179],[8,120000000160,115314096,2671337216,3172979484,6929506880,120000080000,199738296,1327424920,1524312096,13116911512,3608593700,(-8305885280),1931081463,266354136,372434040,8430240572,3885808996]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr41,price13fr2,price13fr3,price13fr13,price13fr6,price13fr7,price13fr111,price13fr167,price13fr88,price13fr177,price13fr15,price13fr178,price13fr184,price13fr57,price13fr186],[2,30000000040,28828524,2229660778,6858510990,71920130,30000020000,49934574,331856230,3321837420,1601426204,4076567170,(-211166909),66588534,93108510,4346086480,1143234072,1601426204]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr41,price13fr2,price13fr18,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr16,price13fr167,price13fr177,price13fr15,price13fr178,price13fr57,price13fr259],[2,30000000040,28828524,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,331856230,1138736606,(-1006225684),223441739,66588534,93108510,1143234072,1006225684]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr38,price13fr18,price13fr20,price13fr4,price13fr13,price13fr7,price13fr110,price13fr16,price13fr111,price13fr167,price13fr177,price13fr15,price13fr178,price13fr57,price13fr192],[1,15000000020,14414262,4698170450,4218595683,2082758118,2118718183,15000010000,165928115,24967287,4794009335,45042306,(-2615433358),903841063,33294267,46554255,571617036,2640400645]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr41,price13fr2,price13fr18,price13fr20,price13fr4,price13fr13,price13fr6,price13fr62,price13fr16,price13fr167,price13fr177,price13fr15,price13fr178,price13fr91,price13fr92],[2,30000000040,28828524,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,1143234072,1138736606,(-1006225684),223441739,66588534,93108510,331856230,1006225684]⟩,⟨[price13fr275,price13fr1,price13fr71,price13fr41,price13fr3,price13fr13,price13fr7,price13fr110,price13fr42,price13fr80,price13fr111,price13fr196,price13fr167,price13fr197,price13fr88,price13fr198,price13fr14,price13fr178],[12,180000000240,399531204,8774732488,431520780,180000120000,81875691,299607444,1909261689,1013627018,1985655470,3228310206,8970911044,4232935508,10270869836,(-1866216342),172971144,558651060]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr2,price13fr79,price13fr13,price13fr88,price13fr84,price13fr226,price13fr200,price13fr307,price13fr308,price13fr309,price13fr50,price13fr57,price13fr215,price13fr218],[1,15000000020,14414262,33294267,1804296850,124836435,15000010000,436857381,46554255,219431256,24967287,283483051,727542294,799813590,1660918710,321944166,35960065,2298750322]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr13,price13fr111,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr307,price13fr309,price13fr50,price13fr57,price13fr310,price13fr215,price13fr136],[4,60000000080,57657048,133177068,60000040000,2910169176,499345740,2746121004,186217020,752888589,99869148,1133932204,1287776664,3733505664,1287776664,8695655548,143840260,10127356576]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr3,price13fr13,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr307,price13fr308,price13fr309,price13fr50,price13fr57,price13fr310,price13fr216],[4,60000000080,57657048,133177068,7217187400,60000040000,499345740,2746121004,186217020,752888589,99869148,1133932204,2910169176,4197945840,6643674840,1287776664,8695655548,7073347140]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr307,price13fr325,price13fr57,price13fr50,price13fr218],[4,60000000080,57657048,133177068,4197945840,7073347140,143840260,60000040000,499345740,2746121004,186217020,752888589,99869148,1133932204,1287776664,1287776664,6643674840,8695655548]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr3,price13fr13,price13fr75,price13fr111,price13fr167,price13fr321,price13fr88,price13fr199,price13fr84,price13fr200,price13fr307,price13fr137,price13fr332,price13fr333],[10,150000000200,144142620,332942670,359600650,150000100000,12553416080,4055771020,1248364350,4347827774,24256613606,3552563245,465542550,249672870,2834830510,9333974420,7567269434,11915307468]⟩]
private theorem price13frk13:FQ.allOk 17 price13frc13=true:=by decide +kernel
@[reducible] private noncomputable def price13frc14:List FQ.C:=[⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr75,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr307,price13fr137,price13fr334,price13fr218],[10,150000000200,144142620,332942670,8885143770,17683367850,359600650,150000100000,16609187100,2858085180,10084744170,465542550,3089512095,571617036,8629825498,16609187100,321944166,39446068000]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr18,price13fr3,price13fr13,price13fr62,price13fr111,price13fr167,price13fr321,price13fr88,price13fr199,price13fr84,price13fr200,price13fr335,price13fr322,price13fr332],[54,810000001080,778370148,1797890418,32362244105,1941843510,810000540000,25889476494,122051854445,2488921725,43508408167,202601774692,47410698581,2513929770,497784345,850449153,146925394352,69397884661]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr75,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr307,price13fr137,price13fr92,price13fr218],[1,15000000020,14414262,33294267,727542294,1768336785,35960065,15000010000,1660918710,(-36135648),364586085,46554255,228465168,24967287,283483051,1338974544,160972083,2334885970]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr13,price13fr111,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr309,price13fr50,price13fr57,price13fr310,price13fr215,price13fr136,price13fr342],[4,60000000080,57657048,133177068,60000040000,2910169176,499345740,2746121004,186217020,752888589,99869148,1287776664,3733505664,1287776664,8695655548,143840260,10127356576,1133932204]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr13,price13fr110,price13fr111,price13fr167,price13fr88,price13fr84,price13fr226,price13fr309,price13fr50,price13fr57,price13fr310,price13fr215,price13fr136,price13fr345],[4,60000000080,57657048,133177068,60000040000,99869148,2510692584,99869148,1947167820,186217020,453281145,2086729848,4132982256,959043224,4301413036,143840260,6631936396,663712460]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr3,price13fr13,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr308,price13fr309,price13fr50,price13fr57,price13fr310,price13fr216,price13fr342],[4,60000000080,57657048,133177068,7217187400,60000040000,499345740,2746121004,186217020,752888589,99869148,2910169176,4197945840,6643674840,1287776664,8695655548,7073347140,1133932204]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr3,price13fr13,price13fr110,price13fr167,price13fr88,price13fr84,price13fr226,price13fr308,price13fr309,price13fr50,price13fr57,price13fr310,price13fr216,price13fr345],[4,60000000080,57657048,133177068,4121243812,60000040000,99869148,99869148,1947167820,186217020,453281145,2510692584,4597422432,6643674840,959043224,4301413036,3977403552,663712460]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr2,price13fr79,price13fr13,price13fr88,price13fr84,price13fr226,price13fr200,price13fr308,price13fr309,price13fr50,price13fr57,price13fr215,price13fr342,price13fr218],[1,15000000020,14414262,33294267,1804296850,124836435,15000010000,436857381,46554255,219431256,24967287,727542294,799813590,1660918710,321944166,35960065,283483051,2298750322]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr2,price13fr79,price13fr13,price13fr110,price13fr88,price13fr84,price13fr226,price13fr200,price13fr308,price13fr309,price13fr50,price13fr57,price13fr215,price13fr218],[18,270000000360,259456716,599296806,23689368719,1113123626,270000180000,283483051,7863432858,837976590,2815830404,165928115,11961829088,17798441232,29896536780,8629825498,647281170,27770319348]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr18,price13fr3,price13fr13,price13fr110,price13fr111,price13fr167,price13fr321,price13fr88,price13fr199,price13fr84,price13fr348,price13fr57,price13fr322,price13fr332],[4,60000000080,57657048,133177068,192415168,143840260,60000040000,99869148,6836090008,99869148,2162698712,10597962668,2250092245,186217020,663712460,2286468144,6512080524,4249428560]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr3,price13fr13,price13fr110,price13fr111,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr325,price13fr50,price13fr57,price13fr351,price13fr218],[2304,34560000046080,33210459648,76709991168,82851989760,34560023040000,208552934660,2390893021820,314746928260,1636013262344,107261003520,454006663779,21238798720,687511794424,1435863686020,1104617663744,172267104132,5307059197868]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr18,price13fr3,price13fr13,price13fr110,price13fr62,price13fr111,price13fr167,price13fr321,price13fr88,price13fr199,price13fr84,price13fr358,price13fr322,price13fr332],[4,60000000080,57657048,133177068,192415168,143840260,60000040000,99869148,959043224,6836090008,99869148,2162698712,10597962668,2250092245,186217020,663712460,6512080524,4249428560]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr110,price13fr62,price13fr167,price13fr88,price13fr84,price13fr226,price13fr50,price13fr358,price13fr218,price13fr332],[4,60000000080,57657048,133177068,2510692584,3977403552,143840260,60000040000,99869148,959043224,99869148,1947167820,186217020,453281145,6643674840,663712460,4301413036,2086729848]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr79,price13fr3,price13fr13,price13fr42,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr217,price13fr213,price13fr308,price13fr309,price13fr50],[2,30000000040,28828524,66588534,137602702,71920130,30000020000,571617036,1356093926,3585902614,460839779,93108510,239760806,1244023758,24967287,3693459234,5306165920,2077813662]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr42,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr213,price13fr325,price13fr50,price13fr186],[2,30000000040,28828524,66588534,6550189678,2488047516,71920130,30000020000,571617036,2600117684,6073950130,460839779,93108510,239760806,24967287,5344777960,3321837420,2350444814]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr3,price13fr13,price13fr42,price13fr111,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr212,price13fr325,price13fr50,price13fr364,price13fr365],[62,930000001240,893684244,2064244554,2229524030,930000620000,17720128116,13954825890,98388598162,223862353946,35972770979,2886363810,7432584986,68962001362,45549063994,89022134130,2942659680,4337347566]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr2,price13fr3,price13fr13,price13fr42,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr212,price13fr325,price13fr50,price13fr259,price13fr366],[4,60000000080,57657048,133177068,7073347140,143840260,60000040000,1143234072,427103309,2601636142,422333818,186217020,479521612,2775749099,364925663,6643674840,2348645790,99869148]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr2,price13fr3,price13fr13,price13fr42,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr212,price13fr325,price13fr50,price13fr192,price13fr367],[2,30000000040,28828524,66588534,3720914216,71920130,30000020000,571617036,1424895277,3723505316,460839779,93108510,239760806,1791655757,1819110739,3938270770,117087610,24967287]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr2,price13fr3,price13fr13,price13fr7,price13fr111,price13fr167,price13fr88,price13fr199,price13fr84,price13fr213,price13fr325,price13fr55,price13fr109,price13fr57],[2,30000000040,28828524,66588534,9038237194,71920130,30000020000,331856230,6550189678,2600117684,6073950130,460839779,93108510,24967287,5344777960,(-3228352258),2350444814,1143234072]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr2,price13fr79,price13fr3,price13fr13,price13fr42,price13fr167,price13fr88,price13fr84,price13fr226,price13fr43,price13fr192,price13fr227,price13fr50,price13fr218],[16,240000000320,230628192,532708272,29547673872,164729892,575361040,240000160000,4572936288,(-2988993804),1011730488,744868080,3466177305,1918086448,826880952,199738296,31396346232,28611582148]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr42,price13fr111,price13fr196,price13fr167,price13fr88,price13fr199,price13fr84,price13fr43,price13fr232,price13fr234],[6,90000000120,86485572,199765602,7210141208,522841494,215760390,90000060000,1714851108,9965512260,5635604438,15724166928,11527060390,2131537947,279325530,719282418,1931664996,149803722]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr3,price13fr13,price13fr7,price13fr110,price13fr42,price13fr80,price13fr111,price13fr196,price13fr167,price13fr197,price13fr88,price13fr84,price13fr235],[12,180000000240,172971144,399531204,8774732488,431520780,180000120000,81875691,299607444,1909261689,1013627018,1985655470,3228310206,8970911044,4232935508,10270869836,558651060,1866216342]⟩,⟨[price13fr275,price13fr70,price13fr71,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr196,price13fr197,price13fr93,price13fr94,price13fr171],[3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,307785785,501637125,(-44920571057),(-45000000060),139662765]⟩,⟨[price13fr275,price13fr70,price13fr71,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr196,price13fr197,price13fr95,price13fr96,price13fr171],[3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,307785785,501637125,(-29920571037),15000000020,139662765]⟩,⟨[price13fr275,price13fr70,price13fr71,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr76,price13fr196,price13fr197,price13fr98,price13fr171],[3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,79429003,307785785,501637125,44920571057,139662765]⟩]
private theorem price13frk14:FQ.allOk 17 price13frc14=true:=by decide +kernel
@[reducible] private noncomputable def price13frc15:List FQ.C:=[⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr115,price13fr14,price13fr116,price13fr117,price13fr118,price13fr119],[60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,11908440,17402700,75987903,28626000,75987903]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr115,price13fr122,price13fr123,price13fr15,price13fr124,price13fr119],[60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,75987903,11908440,17402700,28626000,75987903]⟩,⟨[price13fr74,price13fr1,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr115,price13fr126,price13fr123,price13fr127,price13fr128,price13fr119],[60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,75987903,11908440,17402700,28626000,75987903]⟩,⟨[price13fr74,price13fr38,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr76,price13fr135,price13fr116,price13fr143,price13fr144,price13fr145,price13fr146,price13fr119],[60,818997240,326870988,155728736,187164652,83692830,127825770,70519560,14900820,118176420,116786960,51771960,129716574,10575237,11908440,6827463,388080144,28626000,75987903]⟩,⟨[price13fr74,price13fr1,price13fr70,price13fr38,price13fr18,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr188,price13fr16,price13fr167,price13fr177,price13fr15,price13fr178,price13fr57,price13fr189,price13fr190],[12,10354392,2381688,163799448,94953952,64473280,73299868,14103912,2980164,23635284,126164520,198010032,(-126164520),23867357,3480540,5725200,70072176,126164520,108956996]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr135,price13fr14,price13fr116,price13fr117,price13fr118,price13fr119],[2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,28828524,66588534,251556421,93108510,251556421]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr135,price13fr122,price13fr123,price13fr15,price13fr124,price13fr119],[2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,251556421,28828524,66588534,93108510,251556421]⟩,⟨[price13fr275,price13fr1,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr16,price13fr135,price13fr126,price13fr123,price13fr127,price13fr128,price13fr119],[2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,251556421,28828524,66588534,93108510,251556421]⟩,⟨[price13fr275,price13fr41,price13fr2,price13fr18,price13fr79,price13fr20,price13fr4,price13fr13,price13fr6,price13fr7,price13fr80,price13fr76,price13fr135,price13fr116,price13fr143,price13fr144,price13fr145,price13fr146,price13fr119],[2,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,30000000040,446883478,30077657,28828524,36510877,31138736646,93108510,251556421]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr18,price13fr3,price13fr13,price13fr188,price13fr111,price13fr167,price13fr321,price13fr88,price13fr199,price13fr84,price13fr200,price13fr57,price13fr322,price13fr323,price13fr324],[8,120000000160,115314096,266354136,5844343760,287680520,120000080000,4615615436,19131693440,(-3616923956),6655677544,22883721312,5659915893,372434040,199738296,7111282144,11271461188,4615615436,2267864408]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr110,price13fr353,price13fr167,price13fr88,price13fr199,price13fr84,price13fr200,price13fr325,price13fr50,price13fr57,price13fr354],[18,270000000360,259456716,599296806,73339079928,23042087549,647281170,270000180000,283483051,26657195722,27770319348,63404071554,4126749433,837976590,165928115,61377250840,29896536780,8629825498,26657195722]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr188,price13fr167,price13fr88,price13fr84,price13fr226,price13fr200,price13fr50,price13fr57,price13fr218,price13fr189,price13fr342],[1,15000000020,14414262,33294267,727542294,1768336785,35960065,15000010000,160972083,(-36135648),364586085,46554255,228465168,24967287,1660918710,321944166,2334885970,160972083,283483051]⟩,⟨[price13fr275,price13fr1,price13fr70,price13fr71,price13fr41,price13fr2,price13fr3,price13fr13,price13fr110,price13fr188,price13fr16,price13fr167,price13fr84,price13fr226,price13fr50,price13fr57,price13fr218,price13fr189,price13fr345],[1,15000000020,14414262,33294267,627673146,994350888,35960065,15000010000,24967287,260841231,34890507,(-235873944),46554255,178530594,1660918710,239760806,1336194490,260841231,165928115]⟩]
private theorem price13frk15:FQ.allOk 18 price13frc15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At256x65_0:Rules53 .p 256 ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz av ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut ue ezr erz z0x0 z0x1 d1x2 d1x3
    ·rcases step53 p (1179) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 16 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 17 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 3 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 4 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (257) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 price13frk2 0 hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 0 h.q.he.2 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 6 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 7 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 8 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 20 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 21 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 22 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 24 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (255) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 2 h.q.he.2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 4 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (179) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 5 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d0x0 d1x0
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (165) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 0 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 price13frk6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 3 h.q.he.2 d0x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (89) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 3 h.q.he.2 d0x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 16 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 4 ay d3x1 d4x0
        ·rcases step53 r (180) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ya hg high.eq wax0 wax1 wax2 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d2x1 d2x2
     ·rcases step53 r (180) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 price13frk2 1 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 20 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 d0x1
     ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases step53 b (0) with d4x0|d4x0
         ·rcases step53 i (0) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 1 h.q.ha lm high.eq g0x0 wax0 d0x1 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 d0x0 d0x2 d0x3 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x3 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 d0x0 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 30 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk12 31 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases splitGap53 h.q.hp (by decide) (255) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 5 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 28 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 1 ζ h.q.hi h.b0 h.so h.cz h.pay.pos high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (512) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 29 ζ h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 2 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 w (1024) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 3 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 price13frk6 1 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d1x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 4 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 4 ay d4x1 d5x0
        ·rcases step53 k (512) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 9 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d4x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 30 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 5 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk10 31 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x1 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 3 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 6 ζ h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d2x1 d2x5 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 7 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm lm la high.eq high.w2 g0x1 y
theorem cLocalP64At256x65_1:Rules53 .p 256 ⟨1804296850,1768336785,-1660918710,422333818,949996320,-1372323118,-378379284,0,15000000020,1975028977,24967287,165928115,-436857381,15000010000,14414262,33294267,46554255⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 5 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz re ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz az z0x0 z0x1 d1x2 d1x3
    ·rcases step53 p (1179) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 5 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1 z0x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 10 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 re ez ezr erz az hz.hw z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price13frk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 14 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 16 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 11 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg gr z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 12 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm hg ie her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 17 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 8 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 16 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 uk ur cm ie hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 17 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·rcases splitGap53 h.q.hp (by decide) (102) with d0x0|d0x0
    ·rcases step53 r (204) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 19 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 18 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 20 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x1 d1x2
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 12 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 21 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg ie high.eq wax0 wax1 wax2 d1x0 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 26 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases step53 T (191) with d1x0|d1x0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 5 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 p (793) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 price13frk8 0 h.q.hv.1 h.q.hv.2 un ie lm high.eq g0x0 wax0 d0x1 d1x0 d2x0 d6x0
           ·rcases step53 k (276) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 13 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (848) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 price13frk7 0 un lm high.eq g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d9x0 d10x0
               ·rcases step53 k (277) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 4 lm high.eq g0x0 wax0 d2x0 d3x0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.cz g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 28 ζ h.q.hc h.q.hL h.q.hX h.cz ie high.eq g0x0 wax1 eq7 d0x1 d1x0 d3x0 d4x0 d5x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 29 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 6 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d5x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 price13frk0 0 d0x0 d4x4
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases step53 p (816) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (47) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 price13frk8 1 h.q.hv.1 h.q.hv.2 ie high.eq high.w5 g0x0 wax0 d0x1 d2x0 d3x0 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 6 un d1x0 d6x0
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 price13frk6 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d6x0 d7x0
            ·rcases splitGap53 h.modT (by decide) (47) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ya ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d3x0 d6x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 6 un d1x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 price13frk0 0 d0x0 d4x4
        ·rcases step53 p (823) with d4x0|d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 price13frk6 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 5 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·rcases step53 e (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 6 h.q.hv.1 ie high.w5 g0x0 wax0 d5x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk13 31 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz uv ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 wax1 eq7 d0x1 d1x0 d3x0 d4x0 d5x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 price13frk6 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 5 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 wax1 eq7 d0x1 d1x0 d3x0 d3x2 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 5 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (276) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 13 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d6x0
           ·rcases step53 p (795) with d7x0|d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 14 h.pay.floor high.eq high.w5 g0x0 eq7 d2x0 d6x0 d7x0 d9x0
              ·rcases step53 T (192) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 3 ζ h.q.hc h.q.hL h.q.hX h.cz ie high.eq g0x0 wax1 eq7 d0x1 d3x0 d4x0 d5x0 d6x0 d8x0 d9x0 d10x0
               ·rcases splitGap53 h.modT (by decide) (48) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 7 d5x0 d10x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 4 ζ h.q.hc h.q.hL h.q.hX h.cz h.pay.floor ie high.eq g0x0 wax1 eq7 d3x0 d4x0 d5x0 d6x0 d8x0 d9x0 d11x0
             ·rcases step53 T (192) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 5 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz high.eq g0x0 wax1 eq7 d0x1 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0 d9x0
              ·rcases splitGap53 h.modT (by decide) (48) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 7 d5x0 d9x0 d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor high.eq g0x0 wax1 eq7 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0 d10x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 T (192) with d10x0|d10x0
               ·rcases step53 p (830) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f10 price13frk7 1 un lm high.eq g0x0 wax0 d0x1 d2x0 d3x0 d9x0 d10x0 d11x0
                ·rcases step53 k (277) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 4 lm high.eq g0x0 wax0 d2x0 d3x0 d9x0 d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.cz g0x0 wax1 eq7 d0x1 d2x0 d3x0 d4x0 d5x0 d8x0 d10x0 d12x0
               ·rcases step53 k (277) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 4 lm high.eq g0x0 wax0 d2x0 d3x0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.cz h.pay.floor g0x0 wax1 eq7 d0x1 d2x0 d3x0 d4x0 d5x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 20 ζ h.q.hc h.q.hL h.q.hX h.cz ie g0x0 wax1 eq7 d1x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 21 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 6 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d5x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 price13frk0 1 d1x0 d4x4
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 p (816) with d5x0|d5x0
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 price13frk6 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d6x0 d7x0
            ·rcases step53 r (172) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 5 h.q.hv.1 ya hg ie lm d2x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x0 d4x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 10 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor ie high.eq g0x0 wax1 eq7 d0x1 d2x0 d3x0 d4x0 d5x0 d6x0
          ·rcases step53 k (277) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 price13frk11 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.w5 g0x0 wax0 wax1 d1x0 d2x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0 d7x0
            ·rcases step53 T (192) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ya high.eq g0x0 wax1 eq7 d0x1 d3x0 d4x0 d6x0 d7x0 d8x0
             ·rcases splitGap53 h.modT (by decide) (48) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 7 d4x0 d8x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 price13frk15 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ya hg high.eq wax1 eq7 d3x0 d4x0 d6x0 d7x0 d9x0
         ·rcases splitGap53 h.modT (by decide) (47) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 8 um d1x0 d5x0
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 price13frk6 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d6x0 d7x0
            ·rcases step53 r (172) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 5 h.q.hv.1 ya hg ie lm d2x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d5x0 d6x0 d8x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f5 price13frk2 2 hg high.eq eq7 d4x2 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 wax1 eq7 d3x0 d5x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 price13frk0 1 d1x0 d3x4
     ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
      ·rcases step53 r (170) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 7 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 13 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 price13frk4 8 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 price13frk0 2 d0x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x0 d2x0 d3x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 price13frk1 4 ay d3x1 d4x0
         ·rcases step53 p (2109) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 15 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x3 d1x0 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 price13frk5 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 d0x0 d0x2 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price13frk3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 22 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 23 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price13frk14 24 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm lm high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At256x65

section UnitLocalP64At512x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At512x65_0:Rules53 .p 512 ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases step53 p (2459) with d2x0|d2x0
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
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,z0x0,z0x1,z0x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (256) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ef,her,z0x0,z0x1,z0x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,hg,ef,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
    ·rcases step53 r (513) with d2x0|d2x0
     ·linarith only[hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·linarith only[h.q.he.2,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (511) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (255) with d2x0|d2x0
      ·linarith only[h.q.he.2,d1x0,d2x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,d2x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,g0x0,wax0,wax1,wax2,wax3,d1x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (95) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d2x0,d3x0]
        ·rcases step53 r (342) with d4x0|d4x0
         ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d3x2,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d2x0]
      ·linarith only[d0x0,d1x4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d0x3]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (341) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (511) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d1x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d5x0]
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases step53 r (1024) with d6x0|d6x0
         ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x0,d6x0]
        ·rcases step53 k (1024) with d6x0|d6x0
         ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d2x0,d4x0,d5x1,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d6x0]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x1,d4x2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[ay,d4x1,d5x0]
        ·rcases step53 k (1024) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d4x1,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x1,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (512) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d3x0,d3x1,d4x0]
       ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d3x1,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (512) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d1x2,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d1x1,d2x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At512x65
