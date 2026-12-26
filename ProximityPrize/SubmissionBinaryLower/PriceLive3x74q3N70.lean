import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem cost703x74q3:EvenRules53 32 ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,ay,ezr,az,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,ezr,erz,d0x0,d2x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ezr,erz,d0x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,ya,ez,erz,d0x0,d1x1,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d1x0]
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
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,d2x0]
    ·linarith only[h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (27) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,ie,high.eq,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,uv,ay,cm,hg,high.eq,d0x0,d2x0,d3x0,d4x0]
     ·rcases step53 k (19) with d4x0|d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,ie,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,yn,cm,hg,la,high.eq,d0x0,d3x0,d5x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,cm,hg,high.eq,d0x0,d3x0,d4x0,d5x0]
       ·linarith only[d2x0,d5x4]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,high.eq,d0x0,d1x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,d0x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (10) with d7x0|d7x0
         ·rcases step53 p (18) with d8x0|d8x0
          ·linarith only[h.q.he.1,h.q.hv.1,un,ie,lm,high.eq,d0x0,d1x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 k (26) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d4x1,d5x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d2x0,d4x1,d6x0,d7x0,d9x0]
         ·rcases step53 w (43) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.pay.pos,un,yn,hg,ie,high.w2,d0x0,d4x1,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,d1x0,d2x0,d4x1,d8x0,d9x0]
          ·rcases step53 a (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d6x0,d9x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
        ·rcases step53 T (40) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (12) with d9x0|d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,d1x0,d2x0,d4x1,d5x0,d6x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d7x0,d8x0,d9x0,d10x0]
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x1,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d10x0]
         ·rcases splitGap53 h.modT (by decide) (10) with d8x0|d8x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·linarith only[d7x0,d8x0,d9x0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,d1x0,d2x0,d4x1,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.bi,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0,d9x0,d11x0]
          ·rcases step53 p (4) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d4x1,d5x0,d6x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith only[ay,d10x0,d11x0]
             ·rcases step53 r (24) with d12x0|d12x0
              ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d10x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d12x0,d13x0]
               ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0,d13x0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·rcases step53 p (6) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d4x1,d5x0,d6x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·linarith only[ay,d12x0,d13x0]
               ·rcases step53 r (24) with d14x0|d14x0
                ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,un,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d9x0,d10x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d15x0]
             ·rcases step53 w (45) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d2x0,d5x0,d6x0,d8x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d11x0,d13x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d4x0,d5x0]
       ·rcases step53 p (7) with d6x0|d6x0
        ·rcases step53 T (43) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.pay.floor,un,ie,lm,high.eq,d0x0,d1x0,d3x0,d5x1,d6x0,d7x0]
         ·rcases step53 k (26) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,d1x0,d2x0,d3x0,d5x1,d6x0,d8x0]
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,un,yn,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,d1x0,d2x0,d3x0,d5x1,d7x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
       ·rcases step53 p (53) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,d0x0,d1x0,d4x1,d4x3,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,hg,high.w2,d0x0,d5x0,d6x0]
       ·rcases step53 p (79) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d3x0,d4x3,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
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
       ·rcases splitGap53 h.q.hp (by decide) (12) with d6x0|d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·rcases step53 a (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d7x0,d11x0]
             ·linarith only[h.q.hc,h.pay.pole.1,un,ay,lm,high.w5,d0x0,d1x0,d2x0,d3x3,d7x0,d8x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d7x0,d9x0,d10x0]
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d3x3,d6x0,d7x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,high.w5,d1x0,d6x0,d8x0,d10x0]
          ·linarith only[h.q.he.2,d2x0,d4x1,d8x0]
         ·linarith only[h.q.he.2,h.bi,d2x0,d4x1,d7x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d5x0,d6x0]
       ·rcases step53 k (27) with d6x0|d6x0
        ·linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d2x0,d4x1,d7x0]
         ·rcases step53 w (47) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,d2x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases step53 r (27) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.w5,d1x0,d2x0,d4x1,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d10x0,d11x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.he.2,d2x0,d4x1,d13x0]
              ·linarith only[h.q.he.2,h.bi,d2x0,d4x1,d12x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d4x3]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d2x4,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1,d3x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x0,d2x1,d3x2]
     ·linarith only[ie,high.w2,d2x0,d2x1,d3x1]
     ·linarith only[ie,high.w2,d2x0,d2x1,d3x1]
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
