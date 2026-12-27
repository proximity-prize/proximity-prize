import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsLocalE64Small72
set_option linter.all false
set_option Elab.async false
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
end ProofsLocalE64Small72

section ProofsLocalE64At64x65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1947423700 (.sub (.v 0) (.v 1))) (.mul 1649501500 (.v 1))) (.mul (-1548511500) (.v 2))) (.mul 554389700 (.v 3))) (.mul 725473000 (.sub (.v 4) (.v 5)))) (.mul 1669505200 (.v 6))) (.mul (-770690900) (.sub (.v 7) (.v 5)))) (.mul 261579000 (.v 8))) (.mul 23285600 (.v 9))) (.mul 172056500 (.v 10))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr5:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr6:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr7:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr8:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr9:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr10:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr12:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1947423700 (.sub (.v 0) (.v 1))) (.mul 1649501500 (.v 1))) (.mul (-1548511500) (.v 2))) (.mul 554389700 (.v 3))) (.mul 725473000 (.sub (.v 4) (.v 5)))) (.mul 1669505200 (.v 6))) (.mul (-770690900) (.sub (.v 7) (.v 5)))) (.mul 261579000 (.v 8))) (.mul 5000 (.v 6))) (.mul 23285600 (.v 9))) (.mul 172056500 (.v 10))) (.mul 5000 (.v 11))) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr14:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def Bfr15:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr16:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr17:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr18:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr19:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def Bfr20:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr21:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr22:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def Bfr23:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr24:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr25:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr26:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr27:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def Bfr28:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def Bfr29:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 21))
private noncomputable def Bfr30:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def Bfr31:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 12)) (.v 6)) (.v 9)
private noncomputable def Bfr32:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def Bfr33:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 12)) (.v 4))
private noncomputable def Bfr34:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def Bfr35:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def Bfr36:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr37:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr38:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr39:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def Bfr40:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr41:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def Bfr42:FQ.R:=.eq (.v 4) (.mul 2 (.k 64))
private noncomputable def Bfr43:FQ.R:=.eq (.v 4) (.mul 3 (.k 64))
private noncomputable def Bfr44:FQ.R:=.le (.mul 4 (.k 64)) (.v 4)
private noncomputable def Bfr45:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def Bfr46:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12))
private noncomputable def Bfr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul 2 (.v 9))
private noncomputable def Bfr48:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr49:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr50:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def Bfr51:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr52:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr53:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def Bfr54:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def Bfr55:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def Bfr56:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def Bfr57:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr58:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr59:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def Bfr60:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def Bfr61:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def Bfr62:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 12)
private noncomputable def Bfr63:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr64:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def Bfr65:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr66:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr67:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr68:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def Bfr69:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def Bfr70:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def Bfr71:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def Bfr72:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr73:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr74:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr75:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr76:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def Bfr77:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def Bfr78:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def Bfr79:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 26))
private noncomputable def Bfr80:FQ.R:=.le (.mul 2 (.add (.k 26) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr81:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr82:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def Bfr83:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr84:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def Bfr85:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def Bfr86:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr87:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def Bfr88:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr89:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def Bfr90:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def Bfr91:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def Bfr92:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 1))
private noncomputable def Bfr93:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def Bfr94:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def Bfr95:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr96:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 12)
private noncomputable def Bfr97:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr98:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def Bfr99:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def Bfr100:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr101:FQ.R:=.le (.v 9) (.k 47)
private noncomputable def Bfr102:FQ.R:=.le (.v 12) (.k 6)
private noncomputable def Bfr103:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr104:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr105:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def Bfr106:FQ.R:=.le (.v 10) (.k 20)
private noncomputable def Bfr107:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 7)
private noncomputable def Bfr108:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 10)
private noncomputable def Bfr109:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr110:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr111:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul 2 (.v 9))
private noncomputable def Bfr112:FQ.R:=.le (.v 9) (.k 189)
private noncomputable def Bfr113:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def Bfr114:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 9)
private noncomputable def Bfr115:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 12))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr116:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr117:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def Bfr118:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr119:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def Bfr120:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr121:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr122:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr123:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr124:FQ.R:=.le (.v 2) (.k 54)
private noncomputable def Bfr125:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr126:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 2))
private noncomputable def Bfr127:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def Bfr128:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr129:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def Bfr130:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def Bfr131:FQ.R:=.le (.v 2) (.k 46)
private noncomputable def Bfr132:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr133:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def Bfr134:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def Bfr135:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def Bfr136:FQ.R:=.le (.v 0) (.k 54)
private noncomputable def Bfr137:FQ.R:=.le (.v 4) (.k 7)
private noncomputable def Bfr138:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 1)
private noncomputable def Bfr139:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 0)
private noncomputable def Bfr140:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 3))
private noncomputable def Bfr141:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr142:FQ.R:=.le (.v 3) (.k 54)
private noncomputable def Bfr143:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr144:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr145:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr146:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 24))
private noncomputable def Bfr147:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def Bfr148:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 6))
private noncomputable def Bfr149:FQ.R:=.le (.mul 2 (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr150:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def Bfr151:FQ.R:=.le (.v 2) (.k 50)
private noncomputable def Bfr152:FQ.R:=.le (.v 12) (.k 14)
private noncomputable def Bfr153:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def Bfr154:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 7)
private noncomputable def Bfr155:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def Bfr156:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr157:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def Bfr158:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def Bfr159:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 25))
private noncomputable def Bfr160:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 2)
private noncomputable def Bfr161:FQ.R:=.le (.v 6) (.k 74)
private noncomputable def Bfr162:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 12)
private noncomputable def Bfr163:FQ.R:=.le (.add (.k 74) (.k 1)) (.v 9)
private noncomputable def Bfr164:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr165:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr166:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 8))
private noncomputable def Bfr167:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def Bfr168:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def Bfr169:FQ.R:=.le (.v 6) (.k 18)
private noncomputable def Bfr170:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 4)
private noncomputable def Bfr171:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def Bfr172:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def Bfr173:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr174:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def Bfr175:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 7)
private noncomputable def Bfr176:FQ.R:=.le (.v 5) (.k 52)
private noncomputable def Bfr177:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr178:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 12)
private noncomputable def Bfr179:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 9)
private noncomputable def Bfr180:FQ.R:=.le (.v 3) (.k 55)
private noncomputable def Bfr181:FQ.R:=.le (.add (.k 55) (.k 1)) (.v 3)
private noncomputable def Bfr182:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 12)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr183:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr184:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def Bfr185:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def Bfr186:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def Bfr187:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def Bfr188:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr109,Bfr72],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr71,Bfr72,Bfr73],[1,1,1]⟩,⟨[Bfr71,Bfr139,Bfr140],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr3,Bfr141,Bfr122,Bfr36],[2,1,1,3]⟩,⟨[Bfr164,Bfr141,Bfr122,Bfr165],[3,1,1,2]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr3,Bfr120,Bfr122,Bfr131,Bfr132],[2,1,1,3,3]⟩,⟨[Bfr40,Bfr6,Bfr144,Bfr36,Bfr145],[3,2,1,1,2]⟩]
private theorem Bfrk3:FQ.allOk 4 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr133,Bfr134,Bfr135,Bfr136,Bfr137,Bfr138],[2,4,1,2,2,4]⟩]
private theorem Bfrk4:FQ.allOk 5 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr17,Bfr18,Bfr10,Bfr19,Bfr20,Bfr21,Bfr22],[3,2,3,4,1,1,6]⟩,⟨[Bfr40,Bfr17,Bfr18,Bfr10,Bfr21,Bfr41,Bfr42],[5,3,3,3,1,6,(-4)]⟩,⟨[Bfr40,Bfr17,Bfr18,Bfr10,Bfr21,Bfr41,Bfr43],[5,3,3,3,1,6,(-4)]⟩,⟨[Bfr40,Bfr17,Bfr18,Bfr10,Bfr21,Bfr41,Bfr44],[5,3,3,3,1,6,4]⟩]
private theorem Bfrk5:FQ.allOk 6 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr17,Bfr18,Bfr53,Bfr20,Bfr54,Bfr55,Bfr41,Bfr56],[6,4,2,2,2,3,3,3]⟩,⟨[Bfr40,Bfr18,Bfr53,Bfr55,Bfr57,Bfr41,Bfr58,Bfr59],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[Bfr17,Bfr18,Bfr83,Bfr103,Bfr87,Bfr88,Bfr104,Bfr90],[10,4,6,2,8,5,2,10]⟩,⟨[Bfr3,Bfr55,Bfr118,Bfr119,Bfr120,Bfr121,Bfr122,Bfr48],[8,3,9,6,1,3,4,6]⟩,⟨[Bfr125,Bfr103,Bfr86,Bfr87,Bfr88,Bfr123,Bfr122,Bfr90],[9,2,2,8,5,5,5,10]⟩,⟨[Bfr40,Bfr55,Bfr128,Bfr119,Bfr120,Bfr122,Bfr169,Bfr170],[11,8,2,24,5,5,8,18]⟩,⟨[Bfr3,Bfr55,Bfr57,Bfr118,Bfr119,Bfr121,Bfr58,Bfr59],[5,2,1,6,4,3,(-1),5]⟩]
private theorem Bfrk6:FQ.allOk 7 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr40,Bfr127,Bfr53,Bfr55,Bfr128,Bfr120,Bfr122,Bfr129,Bfr130],[29,10,12,(-10),2,5,5,10,18]⟩,⟨[Bfr40,Bfr127,Bfr53,Bfr55,Bfr128,Bfr120,Bfr122,Bfr150,Bfr151],[11,10,12,(-10),2,5,5,10,18]⟩,⟨[Bfr125,Bfr85,Bfr103,Bfr87,Bfr88,Bfr123,Bfr122,Bfr154,Bfr124],[22,(-2),4,12,9,10,10,2,18]⟩,⟨[Bfr171,Bfr172,Bfr173,Bfr87,Bfr174,Bfr175,Bfr176,Bfr177,Bfr109],[9,8,20,96,36,1,9,49,379]⟩]
private theorem Bfrk7:FQ.allOk 8 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr23,Bfr24,Bfr25,Bfr1,Bfr17,Bfr26,Bfr27,Bfr28,Bfr29,Bfr30],[5,7,3,3,1,1,6,(-3),5,1]⟩,⟨[Bfr24,Bfr17,Bfr26,Bfr27,Bfr74,Bfr28,Bfr30,Bfr75,Bfr76,Bfr77],[7,1,1,6,3,(-3),1,3,3,8]⟩,⟨[Bfr17,Bfr82,Bfr83,Bfr84,Bfr85,Bfr86,Bfr87,Bfr88,Bfr89,Bfr90],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[Bfr3,Bfr82,Bfr85,Bfr86,Bfr87,Bfr88,Bfr123,Bfr122,Bfr124,Bfr89],[8,6,6,12,12,3,4,4,6,6]⟩,⟨[Bfr3,Bfr82,Bfr85,Bfr87,Bfr88,Bfr123,Bfr122,Bfr124,Bfr126,Bfr104],[8,6,6,12,3,4,4,6,6,12]⟩,⟨[Bfr125,Bfr155,Bfr156,Bfr157,Bfr122,Bfr158,Bfr159,Bfr160,Bfr109,Bfr161],[62,(-10),6,4,20,1,34,40,32,2]⟩]
private theorem Bfrk8:FQ.allOk 9 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11],[1,261579000,2381093850,355754450,436185200,13884350,266588650,31333550,23285600,172056500,45217900,711588650]⟩]
private theorem Bfrk9:FQ.allOk 11 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr13,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr14,Bfr15,Bfr16],[1,261579000,1229778100,1041347850,231976950,20727350,277194850,23285600,172056500,45217900,5000,439732100,493496050]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr24,Bfr17,Bfr7,Bfr8,Bfr10,Bfr14,Bfr60,Bfr65,Bfr66],[3,784737000,6197957500,1867029300,654787900,431314000,1325080600,69856800,1167992700,15000,493496050,1189426900,516169500]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr24,Bfr17,Bfr7,Bfr8,Bfr10,Bfr67,Bfr14,Bfr15,Bfr65,Bfr68],[1,261579000,2030334200,1898901100,472768700,770690900,23285600,389330900,172056500,5000,364649000,725473000,986992100]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr24,Bfr17,Bfr7,Bfr8,Bfr9,Bfr10,Bfr14,Bfr60,Bfr78,Bfr79],[3,784737000,1867029300,654787900,431314000,1325080600,69856800,516169500,135653700,15000,493496050,6197957500,5008530600]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr24,Bfr17,Bfr7,Bfr8,Bfr9,Bfr10,Bfr14,Bfr60,Bfr80],[3,784737000,6197957500,1867029300,654787900,431314000,1325080600,69856800,516169500,135653700,15000,493496050,1189426900]⟩]
private theorem Bfrk10:FQ.allOk 12 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr12,Bfr1,Bfr25,Bfr6,Bfr31,Bfr10,Bfr32,Bfr33,Bfr34,Bfr35,Bfr36,Bfr37,Bfr38,Bfr39],[27,7062633000,21001607850,8043899400,370626450,3801730800,18016242800,55709778600,64754068400,60211084700,20808202650,14128461750,258084750,39354451000]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr9,Bfr10,Bfr33,Bfr34,Bfr35,Bfr36,Bfr37,Bfr45,Bfr46,Bfr47,Bfr39],[1,261579000,297922200,172056500,45217900,953610300,2573083750,3132192150,968259550,510050850,256930350,580251950,11642800,1907215600]⟩,⟨[Bfr12,Bfr48,Bfr49,Bfr6,Bfr9,Bfr10,Bfr50,Bfr32,Bfr33,Bfr34,Bfr36,Bfr37,Bfr51,Bfr52],[1,1578723500,699208300,297922200,172056500,45217900,261579000,946428300,2023648600,1909346500,2387902000,510050850,606534500,11642800]⟩,⟨[Bfr12,Bfr1,Bfr24,Bfr49,Bfr17,Bfr7,Bfr8,Bfr9,Bfr10,Bfr14,Bfr15,Bfr33,Bfr60,Bfr61],[1,261579000,1948207350,1008123350,479812450,777734650,23285600,172056500,45217900,2016251700,385780250,(-1008123350),500539800,1283729950]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr24,Bfr17,Bfr7,Bfr8,Bfr62,Bfr14,Bfr33,Bfr60,Bfr63,Bfr64],[1,261579000,1669510200,384457720,773328520,223066460,520988660,23285600,237885380,475775760,(-237885380),243793810,551493520,379437020]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr8,Bfr9,Bfr10,Bfr15,Bfr33,Bfr39,Bfr60,Bfr69,Bfr70],[1,261579000,120998700,3198013000,297922200,23285600,172056500,45217900,1548511500,22608950,45212900,374040975,22608950,1302471650]⟩,⟨[Bfr12,Bfr1,Bfr48,Bfr24,Bfr25,Bfr17,Bfr7,Bfr9,Bfr31,Bfr10,Bfr14,Bfr33,Bfr60,Bfr81],[1,261579000,918914000,3091861700,355652100,1099721800,1397644000,172056500,23285600,45217900,2565143600,(-1282569300),1027306750,1305854900]⟩,⟨[Bfr12,Bfr1,Bfr24,Bfr6,Bfr31,Bfr10,Bfr15,Bfr33,Bfr39,Bfr37,Bfr38,Bfr100,Bfr101,Bfr102],[9,2354211000,164498422875,2681299800,6234856125,1267243600,178435026375,91905693900,183811342800,29154743150,86028250,156744437200,6111313975,85240696525]⟩,⟨[Bfr12,Bfr1,Bfr24,Bfr6,Bfr31,Bfr10,Bfr15,Bfr33,Bfr97,Bfr39,Bfr37,Bfr38,Bfr101,Bfr93],[324,84751596000,278427781750,96526792800,26499515750,45620769600,780145507750,41984600750,98619801100,478446785900,58720675825,3097017000,22051998350,398057717150]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr31,Bfr10,Bfr15,Bfr33,Bfr39,Bfr38,Bfr100,Bfr93,Bfr105],[9,2354211000,8725612100,24952310350,2681299800,123542150,1267243600,13936603500,553683400,1107321800,86028250,7082940400,9418974500,8597268300]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr10,Bfr15,Bfr33,Bfr97,Bfr39,Bfr37,Bfr38,Bfr93,Bfr106],[1,261579000,793574500,1807643500,297922200,278073900,1548511500,116428000,278073900,1345146600,135197300,23285600,1215419100,247084300]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr31,Bfr10,Bfr15,Bfr33,Bfr97,Bfr39,Bfr93,Bfr107,Bfr108],[1,261579000,518663600,1540211150,297922200,23285600,45217900,1548511500,23285600,187189650,795324800,740674500,95400550,172056500]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr9,Bfr10,Bfr33,Bfr110,Bfr39,Bfr37,Bfr47,Bfr36,Bfr69],[1,261579000,4740165500,1160503900,297922200,172056500,45217900,1790792600,3070655300,3581580200,510050850,11642800,1548511500,1674364600]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr9,Bfr10,Bfr15,Bfr33,Bfr110,Bfr39,Bfr37,Bfr45,Bfr36,Bfr111,Bfr112],[31,8108949000,9235588200,5333751500,1401754900,17615123300,61461171800,10952509900,122922188600,41330978350,45092202800,30388733200,1636896900,2551940200]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr9,Bfr10,Bfr33,Bfr39,Bfr37,Bfr45,Bfr36,Bfr113,Bfr114],[3,784737000,2403587300,4948504500,893766600,516169500,135653700,1370298500,2740582000,831584550,2604943300,4645534500,1234644800,69856800]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr10,Bfr33,Bfr110,Bfr39,Bfr37,Bfr45,Bfr36,Bfr81,Bfr115],[1,261579000,2088128100,297922200,172056500,45217900,953610300,559108400,1907215600,510050850,1300994400,2012323600,230956100,11642800]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr10,Bfr15,Bfr33,Bfr110,Bfr39,Bfr37,Bfr47,Bfr116,Bfr117],[1,261579000,5900669400,297922200,172056500,45217900,4740165500,1790792600,3070655300,3581580200,510050850,11642800,(-3191654000),1674364600]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr10,Bfr33,Bfr110,Bfr39,Bfr37,Bfr51,Bfr36,Bfr46,Bfr111],[1,261579000,2088128100,297922200,172056500,45217900,953610300,559108400,1907215600,510050850,1300994400,2012323600,837182300,11642800]⟩,⟨[Bfr12,Bfr1,Bfr9,Bfr10,Bfr33,Bfr97,Bfr39,Bfr37,Bfr51,Bfr36,Bfr115,Bfr142,Bfr143,Bfr122],[1,261579000,172056500,45217900,(-116428000),510929900,1810858600,717337300,315255700,2096623200,11642800,414572900,1279890900,297922200]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr10,Bfr33,Bfr97,Bfr39,Bfr51,Bfr36,Bfr115,Bfr146,Bfr147],[1,261579000,1416143160,297922200,172056500,45217900,(-116428000),223994980,663118920,454951080,2236318580,11642800,286934920,1020101700]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr10,Bfr33,Bfr39,Bfr37,Bfr36,Bfr115,Bfr61,Bfr152,Bfr153],[1,261579000,1626215900,297922200,172056500,45217900,2023648600,4047292200,510050850,1781367500,11642800,1203798200,2140076600,4973021500]⟩,⟨[Bfr12,Bfr1,Bfr9,Bfr10,Bfr14,Bfr33,Bfr97,Bfr37,Bfr36,Bfr61,Bfr162,Bfr122,Bfr109,Bfr163],[7,1831053000,1204395500,316525300,7095627600,(-12096703300),4274453500,1940363950,10839580500,20235478400,12096703300,2085455400,7740301600,162999200]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr9,Bfr10,Bfr33,Bfr97,Bfr39,Bfr37,Bfr36,Bfr178,Bfr179,Bfr143,Bfr180],[1,261579000,297922200,172056500,45217900,(-142341200),329900300,1034913800,368234700,1548511500,142341200,23285600,2329310800,182079700]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr31,Bfr10,Bfr33,Bfr97,Bfr39,Bfr36,Bfr178,Bfr143,Bfr181],[9,2354211000,402299600,2681299800,1548508500,209570400,406961100,(-172031800),1589306300,6013116600,13936603500,381602200,18413774800,6666070500]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr9,Bfr10,Bfr15,Bfr32,Bfr33,Bfr97,Bfr39,Bfr37,Bfr182],[1,261579000,2013710200,103226800,297922200,172056500,45217900,1548511500,405139700,1331847100,278073900,2155426000,742906850,23285600]⟩,⟨[Bfr12,Bfr2,Bfr3,Bfr24,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr32,Bfr33,Bfr183,Bfr184,Bfr185],[3,5270049700,1804847250,1464527100,62182050,831584550,69856800,516169500,135653700,261519100,784557300,695930850,(-261713800),(-784737000)]⟩,⟨[Bfr12,Bfr2,Bfr3,Bfr24,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr32,Bfr33,Bfr183,Bfr186,Bfr187],[3,5270049700,1804847250,1464527100,62182050,831584550,69856800,516169500,135653700,261519100,784557300,695930850,(-134800),261579000]⟩,⟨[Bfr12,Bfr2,Bfr3,Bfr24,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr50,Bfr32,Bfr33,Bfr183,Bfr188],[3,5270049700,1804847250,1464527100,62182050,831584550,69856800,516169500,135653700,523023200,261519100,784557300,695930850,261713800]⟩]
private theorem Bfrk11:FQ.allOk 13 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr31,Bfr91,Bfr15,Bfr32,Bfr33,Bfr39,Bfr38,Bfr92,Bfr93,Bfr94],[13,3400527000,6616962550,26336886600,3872988600,108047350,1375290950,20130649500,3962604850,14344480100,12838475800,194665450,1375290950,15858062900,1267243600]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr31,Bfr10,Bfr91,Bfr15,Bfr32,Bfr33,Bfr39,Bfr92,Bfr93,Bfr95],[3,784737000,1227506050,5044518750,893766600,69856800,1167992700,137683650,4645534500,794653150,2591499900,2004372200,137683650,2222023500,516169500]⟩,⟨[Bfr12,Bfr1,Bfr24,Bfr6,Bfr31,Bfr10,Bfr96,Bfr15,Bfr33,Bfr97,Bfr39,Bfr37,Bfr38,Bfr98,Bfr99],[54,14125266000,3068987275,16087798800,741252900,7603461600,44685392575,86688608275,(-41363292175),30556569875,39499425150,28256923500,516169500,44685392575,67900182675]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr9,Bfr10,Bfr96,Bfr14,Bfr33,Bfr97,Bfr51,Bfr36,Bfr115,Bfr99,Bfr98,Bfr93],[29,7585791000,8639743800,4989638500,1311319100,21242147400,6260128200,(-24618559400),10744283900,3280579200,54940236700,337641200,46556978000,21242147400,29582949300]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr10,Bfr91,Bfr33,Bfr39,Bfr37,Bfr51,Bfr36,Bfr115,Bfr148,Bfr149],[3,784737000,14824690700,893766600,516169500,135653700,6420229800,6070945800,12141876600,1530152550,4973021500,10317124000,34928400,6420229800,11307669900]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr10,Bfr91,Bfr33,Bfr39,Bfr37,Bfr51,Bfr36,Bfr115,Bfr166,Bfr65],[3,784737000,14824690700,893766600,516169500,135653700,6420229800,6070945800,12141876600,1530152550,4973021500,10317124000,34928400,6420229800,11307669900]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr9,Bfr10,Bfr96,Bfr14,Bfr33,Bfr37,Bfr51,Bfr36,Bfr115,Bfr167,Bfr168],[3,784737000,7286244100,893766600,516169500,135653700,4887440100,10473463200,(-5236724100),1530152550,1203798200,6547900700,34928400,4887440100,11307669900]⟩]
private theorem Bfrk12:FQ.allOk 14 Bfrc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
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
  exact Int.not_lt.mp fun ζ=>FQ.f11 Bfrk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hK h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 un erz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 un hg ie hw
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.floor un lm high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 1 ζ h.q.hc h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 2 ζ h.q.he.2 h.q.ha h.bi h.pay.pole.1 un cm lm high.eq d0x0 d2x0 d3x0 d4x1 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d2x0 d2x1
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 3 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un hg ie high.eq d2x0 d3x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos av hg high.eq d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos un hg d2x0 d3x0 d5x0
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un ut hg ie d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 un ie high.eq d1x0 d2x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d4x1 d5x0
       ·rcases step53 r (52) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 h.b0 h.so hg ie high.eq d2x0 d3x0 d4x1 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 3 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg d2x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor un hg high.eq d2x0 d4x2
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
       ·rcases splitGap53 h.modT (by decide) (5) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor ay ie lm high.eq d1x0 d3x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay ie lm high.eq d1x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 2 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ya ie high.eq high.w5 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 p (47) with d6x0|d6x0
        ·rcases step53 a (6) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq d1x0 d2x0 d3x1 d5x0 d6x0 d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq high.w5 d1x0 d2x0 d3x1 d6x0 d8x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d7x0
         ·rcases step53 w (88) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ie high.eq d1x0 d3x1 d5x0 d7x0 d8x0
          ·rcases step53 T (20) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie high.eq high.w5 d1x0 d2x0 d3x1 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ie high.eq high.w5 d1x0 d7x0 d8x0 d9x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x3 d4x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d5x1 d6x0
        ·rcases step53 p (189) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 13 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x3 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x1 d4x0 d5x1 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x2 d5x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ie high.eq d0x0 d1x0 d2x0 d3x3 d4x0 d4x1
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hi high.eq d0x0 d1x0 d3x1 d3x2 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x2 d5x3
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
                   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 3 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d12x0 d17x0
                   ·rcases step53 k (53) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 4 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 3 ζ h.q.hc h.bi h.pay.pole.1 un ya hg high.eq high.w5 d3x1 d4x0 d5x3 d16x0 d17x0 d18x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 4 h.q.hi ay high.eq d1x0 d2x0 d3x1 d4x0 d12x0 d15x0 d16x0
                 ·rcases step53 p (141) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.he.2 ya hg high.eq high.w5 d3x1 d4x0 d15x0 d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.hi d3x1 d4x0 d14x0 d17x0
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.he.2 ya hg high.eq high.w5 d3x1 d4x0 d15x0 d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.hi d3x1 d4x0 d14x0 d17x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 high.eq d1x0 d2x0 d12x0 d13x0 d14x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 ay d13x0 d14x0
                ·rcases step53 e (0) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d3x1 d4x0 d15x0
                 ·rcases step53 b (0) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 18 ζ h.q.hc h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d3x1 d4x0 d5x3 d12x0 d15x0 d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 1 h.q.he.2 h.bi d3x1 d4x0 d16x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq high.w5 d1x0 d3x1 d4x0 d5x3 d11x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x0 d5x3 d10x0 d11x0
            ·rcases step53 r (50) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.he.2 ya hg high.eq high.w5 d3x1 d4x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d4x0 d5x3 d8x0 d9x0 d11x0
           ·rcases step53 k (54) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.he.2 high.eq high.w5 d1x0 d2x0 d3x1 d4x0 d9x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·rcases step53 p (74) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 5 h.q.he.2 high.eq high.w5 d1x0 d4x0 d5x3 d8x0 d10x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 21 ζ h.q.hc h.pay.pole.1 un hg high.eq high.w5 d2x0 d4x0 d8x0 d9x0 d11x0 d12x0 d13x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 1 h.q.he.2 d3x1 d4x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 1 h.q.he.2 h.bi d3x1 d4x0 d11x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x0 d5x3 d7x0 d8x0
         ·rcases step53 w (93) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d2x0 d3x1 d4x0 d5x3 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 5 h.q.he.2 high.eq high.w5 d1x0 d3x1 d4x0 d6x0 d8x0
        ·rcases step53 p (52) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d3x1 d4x0 d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.pay.floor high.eq high.w5 d1x0 d2x0 d6x0 d7x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 1 h.q.he.2 d3x1 d4x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 1 h.q.he.2 h.bi d3x1 d4x0 d9x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d3x1 d4x0 d8x0
          ·rcases step53 k (55) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 22 ζ h.q.hc h.bi h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d4x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor un high.eq high.w5 d1x0 d4x0 d6x0 d8x0 d9x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hi high.eq high.w2 d0x0 d1x0 d3x2 d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ie lm high.eq high.w5 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ie lm high.eq high.w5 d1x0 d2x0 d3x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 25 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 26 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 27 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalE64At64x65
