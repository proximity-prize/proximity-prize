import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x524tr3:EvenRules53 512 ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,ez,ezr,d0x0,d1x0,d2x0]
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,ez,ezr,d0x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,ezr,d0x0,d2x0,d3x0,d4x0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
        ·linarith only[d3x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,d0x0,d2x0,d4x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ez,erz,d0x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pos,uv,uk,ez,ezr,erz,d0x0,d2x0,d4x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,ut,ez,d0x0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,ezr,d0x0,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ay,ez,erz,d0x0,d1x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith only[d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,d0x0,d1x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ez,erz,d0x0,d1x0,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ez,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,ut,ez,erz,d0x0,d1x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ez,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ez,erz,d0x0,d1x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ez,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ez,erz,d0x0,d1x0,d1x1,d1x2,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ez,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ez,erz,d0x0,d1x0,d1x1,d1x3,d2x0]
   ·rcases step53 a (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,ut,ez,d0x0,d1x0,d1x1,d1x2,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,ez,d0x0,d1x0,d1x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,ut,rb,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,un,uk,ez,kz,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (170) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·linarith only[d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.pay.floor,un,cm,hg,ie,lm,high.w2,d0x0,d1x0,d3x1]
    ·linarith only[h.q.hv.1,h.q.ha,h.bi,ut,cm,hg,ie,high.eq,d0x0,d1x0,d2x0,d2x2,d2x3]
    ·linarith only[h.q.he.2,h.q.ha,hg,lm,high.eq,high.w2,d0x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·linarith only[d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 w (614) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,hg,ie,la,hw,high.eq,d2x0,d4x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.pay.pos,hg,ie,high.eq,d2x0,d4x0,d6x0,d7x0]
        ·rcases step53 k (307) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,hg,ie,d2x0,d4x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,hg,ie,d2x0,d4x0,d5x0,d6x0,d7x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d3x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (171) with d8x0|d8x0
          ·rcases splitGap53 h.modT (by decide) (170) with d9x0|d9x0
           ·rcases step53 p (658) with d10x0|d10x0
            ·linarith only[h.q.he.1,h.q.hv.1,un,ie,lm,high.eq,d1x0,d5x0,d6x1,d8x0,d9x0,d10x0]
            ·rcases step53 k (426) with d11x0|d11x0
             ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d5x0,d7x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,lm,high.eq,d1x0,d6x1,d8x0,d9x0,d11x0]
           ·rcases step53 k (426) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d5x0,d7x0,d10x0]
            ·rcases step53 T (685) with d11x0|d11x0
             ·rcases step53 w (683) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,d0x0,d1x0,d6x1,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ie,lm,high.eq,d1x0,d6x1,d8x0,d10x0,d11x0,d12x0]
             ·rcases splitGap53 h.modT (by decide) (171) with d12x0|d12x0
              ·linarith only[d2x0,d11x0,d12x0]
              ·rcases step53 w (683) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,d0x0,d1x0,d2x0,d10x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,lm,high.eq,d1x0,d6x1,d8x0,d10x0,d13x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,d1x0,d5x0,d6x1,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (171) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,hg,ie,high.eq,high.w5,d5x0,d6x1,d7x0,d8x0]
          ·rcases step53 T (680) with d9x0|d9x0
           ·rcases step53 k (426) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d5x0,d8x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (172) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,d1x0,d6x1,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,d1x0,d5x0,d6x1,d9x0,d11x0]
           ·rcases splitGap53 h.modT (by decide) (170) with d10x0|d10x0
            ·linarith only[d2x0,d9x0,d10x0]
            ·rcases step53 p (644) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d1x0,d5x0,d6x1,d8x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·linarith only[ay,d12x0,d13x0]
               ·rcases step53 r (344) with d14x0|d14x0
                ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d8x0,d12x0,d14x0]
                ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,d1x0,d2x0,d5x0,d10x0,d11x0,d14x0]
             ·rcases step53 k (426) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d5x0,d8x0,d12x0]
              ·rcases step53 p (646) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,d1x0,d5x0,d6x1,d8x0,d13x0,d14x0]
                ·rcases step53 r (344) with d15x0|d15x0
                 ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d8x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ie,high.w5,d1x0,d2x0,d10x0,d11x0,d12x0,d15x0]
               ·rcases step53 w (685) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,hg,ie,d2x0,d8x0,d10x0,d12x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ie,high.w5,d1x0,d2x0,d10x0,d12x0,d13x0,d14x0]
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 w (614) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,ie,la,hw,high.eq,d2x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,d2x0,d6x0,d7x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,high.eq,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,h.pay.floor,ie,high.eq,d1x0,d2x0,d4x0,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith only[d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d3x0,d5x0,d7x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d6x1,d6x3]
        ·linarith only[h.q.hi,high.eq,high.w2,d0x0,d1x0,d3x0,d6x1,d6x2]
        ·linarith only[h.q.he.1,high.eq,d0x0,d1x0,d3x0,d6x1]
        ·linarith only[h.q.he.1,high.eq,d0x0,d1x0,d3x0,d6x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[ay,d3x1,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (205) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,d2x0,d3x1,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,hg,ie,d2x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ie,high.eq,d1x0,d2x0,d3x1,d3x2,d3x3,d5x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[ay,d3x1,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,hg,ie,hw,high.eq,d2x0,d3x2,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,d1x0,d2x0,d3x1,d3x2,d3x3,d5x0,d6x1]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·rcases step53 p (663) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (209) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·linarith only[h.q.he.2,ay,high.eq,high.w5,d1x0,d3x3,d5x0,d7x0,d8x0,d10x0,d12x0]
              ·linarith only[h.q.he.2,d6x1,d7x0,d12x0]
             ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d11x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.pay.floor,ya,high.eq,high.w5,d5x0,d8x0,d9x0,d10x0,d12x0]
              ·linarith only[h.q.he.2,d6x1,d7x0,d12x0]
             ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d11x0]
           ·rcases step53 k (442) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.w5,d1x0,d5x0,d6x1,d7x0,d9x0,d10x0]
            ·rcases step53 w (746) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith only[h.pay.floor,high.eq,d1x0,d6x1,d7x0,d8x0,d9x0,d10x0,d11x0,d13x0]
               ·linarith only[h.q.he.2,d6x1,d7x0,d13x0]
              ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d12x0]
             ·rcases step53 r (421) with d12x0|d12x0
              ·linarith only[h.q.he.2,high.w5,d1x0,d6x1,d7x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (210) with d13x0|d13x0
               ·linarith only[h.q.he.2,d12x0,d13x0]
               ·rcases step53 a (146) with d14x0|d14x0
                ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,high.eq,d1x0,d2x0,d5x0,d6x1,d7x0,d8x0,d13x0,d14x0]
                ·rcases step53 e (0) with d15x0|d15x0
                 ·linarith only[h.q.hi,d6x1,d7x0,d15x0]
                 ·rcases step53 w (748) with d16x0|d16x0
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·rcases step53 i (0) with d18x0|d18x0
                    ·linarith only[h.pay.floor,d8x0,d10x0,d14x0,d15x0,d16x0,d18x0]
                    ·linarith only[h.q.he.2,d6x1,d7x0,d18x0]
                   ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d17x0]
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·rcases step53 i (0) with d18x0|d18x0
                    ·linarith only[h.pay.floor,high.eq,high.w5,d1x0,d5x0,d8x0,d15x0,d16x0,d18x0]
                    ·linarith only[h.q.he.2,d6x1,d7x0,d18x0]
                   ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d17x0]
          ·rcases step53 a (140) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with d10x0|d10x0
            ·rcases step53 w (744) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (208) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (67) with d13x0|d13x0
               ·rcases step53 k (441) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (206) with d15x0|d15x0
                 ·rcases step53 a (128) with d16x0|d16x0
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (63) with d17x0|d17x0
                   ·rcases splitGap53 h.q.hp (by decide) (205) with d18x0|d18x0
                    ·rcases step53 k (440) with d19x0|d19x0
                     ·rcases step53 a (121) with d20x0|d20x0
                      ·rcases step53 w (736) with d21x0|d21x0
                       ·rcases splitGap53 h.q.hp (by decide) (203) with d22x0|d22x0
                        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (58) with d23x0|d23x0
                         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,high.w5,d1x0,d2x0,d3x3,d5x0,d6x1,d7x0,d23x0]
                         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ya,high.eq,high.w5,d1x0,d2x0,d3x3,d5x0,d6x1,d7x0,d22x0,d23x0]
                        ·linarith only[h.q.hi,d5x0,d6x1,d7x0,d19x0,d21x0,d22x0]
                       ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d6x1,d7x0,d20x0,d21x0]
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (60) with d21x0|d21x0
                       ·linarith only[ay,d20x0,d21x0]
                       ·rcases step53 e (0) with d22x0|d22x0
                        ·linarith only[h.q.hi,d6x1,d7x0,d22x0]
                        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,high.eq,high.w5,d1x0,d2x0,d3x3,d5x0,d6x1,d7x0,d19x0,d22x0]
                     ·rcases step53 e (0) with d20x0|d20x0
                      ·linarith only[h.q.hi,d6x1,d7x0,d20x0]
                      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,high.eq,high.w5,d1x0,d2x0,d3x3,d6x1,d7x0,d18x0,d19x0,d20x0]
                    ·linarith only[h.q.hi,ay,high.eq,d1x0,d5x0,d6x1,d7x0,d14x0,d17x0,d18x0]
                   ·rcases step53 r (412) with d18x0|d18x0
                    ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d6x1,d7x0,d17x0,d18x0]
                    ·linarith only[high.eq,d1x0,d5x0,d14x0,d16x0,d18x0]
                  ·rcases step53 k (440) with d17x0|d17x0
                   ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d5x0,d6x1,d7x0,d16x0,d17x0]
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·linarith only[h.q.hc,h.pay.pole.1,hg,high.eq,high.w5,d2x0,d3x3,d7x0,d15x0,d16x0,d17x0,d18x0,d19x0]
                     ·linarith only[h.q.he.2,d6x1,d7x0,d19x0]
                    ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d18x0]
                 ·rcases step53 p (708) with d16x0|d16x0
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·rcases step53 i (0) with d18x0|d18x0
                    ·linarith only[high.eq,high.w5,d1x0,d3x3,d5x0,d6x1,d7x0,d14x0,d16x0,d18x0]
                    ·linarith only[h.q.he.2,d6x1,d7x0,d18x0]
                   ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d17x0]
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·rcases step53 i (0) with d18x0|d18x0
                    ·linarith only[high.w5,d1x0,d5x0,d6x1,d7x0,d14x0,d15x0,d18x0]
                    ·linarith only[h.q.he.2,d6x1,d7x0,d18x0]
                   ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d17x0]
                ·rcases step53 e (0) with d15x0|d15x0
                 ·linarith only[h.q.hi,d6x1,d7x0,d15x0]
                 ·rcases splitGap53 h.q.hp (by decide) (207) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.bi,h.pay.pole.1,high.eq,high.w5,d1x0,d2x0,d3x3,d6x1,d7x0,d14x0,d15x0,d16x0]
                  ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,high.eq,d1x0,d2x0,d3x3,d5x0,d6x1,d7x0,d13x0,d15x0,d16x0]
               ·rcases step53 k (441) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,high.eq,high.w5,d1x0,d5x0,d6x1,d7x0,d13x0,d14x0]
                ·rcases step53 r (416) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d6x1,d7x0,d13x0,d15x0]
                 ·rcases step53 b (0) with d16x0|d16x0
                  ·rcases step53 i (0) with d17x0|d17x0
                   ·rcases step53 p (696) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d3x3,d7x0,d12x0,d14x0,d17x0,d18x0]
                    ·rcases step53 w (743) with d19x0|d19x0
                     ·rcases step53 p (699) with d20x0|d20x0
                      ·linarith only[h.q.he.2,hg,high.eq,d3x3,d5x0,d7x0,d14x0,d17x0,d19x0,d20x0]
                      ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,hg,d2x0,d7x0,d12x0,d14x0,d15x0,d16x0,d19x0,d20x0]
                     ·linarith only[h.q.he.2,high.w5,d1x0,d12x0,d17x0,d19x0]
                   ·linarith only[h.q.he.2,d6x1,d7x0,d17x0]
                  ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d16x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,d6x1,d7x0,d13x0]
               ·linarith only[h.q.hc,h.bi,h.pay.pole.1,hg,high.eq,d2x0,d3x3,d5x0,d6x1,d7x0,d11x0,d12x0,d13x0]
             ·linarith only[h.q.he.2,ay,high.eq,high.w5,d1x0,d6x1,d7x0,d10x0,d11x0]
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hi,d6x1,d7x0,d11x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 k (442) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[ya,high.eq,high.w5,d1x0,d5x0,d10x0,d11x0,d13x0,d14x0]
                ·linarith only[h.q.he.2,d6x1,d7x0,d14x0]
               ·rcases step53 p (680) with d14x0|d14x0
                ·rcases step53 i (0) with d15x0|d15x0
                 ·linarith only[h.q.he.2,high.eq,high.w5,d1x0,d3x3,d7x0,d9x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.he.2,d6x1,d7x0,d15x0]
                ·rcases step53 r (419) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·linarith only[ya,hg,high.eq,high.w5,d10x0,d11x0,d15x0,d16x0]
                  ·linarith only[h.q.he.2,d6x1,d7x0,d16x0]
                 ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,high.eq,d1x0,d2x0,d3x3,d5x0,d7x0,d9x0,d11x0,d12x0,d15x0]
              ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d12x0]
           ·rcases splitGap53 h.q.hp (by decide) (209) with d10x0|d10x0
            ·linarith only[h.q.he.2,hg,high.eq,high.w5,d6x1,d7x0,d9x0,d10x0]
            ·rcases step53 k (442) with d11x0|d11x0
             ·linarith only[h.q.he.2,high.w5,d1x0,d5x0,d6x1,d7x0,d10x0,d11x0]
             ·rcases step53 p (668) with d12x0|d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,d6x1,d7x0,d13x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (71) with d14x0|d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·linarith only[h.pay.floor,ay,high.eq,d1x0,d10x0,d11x0,d12x0,d13x0,d14x0,d16x0]
                  ·linarith only[h.q.he.2,d6x1,d7x0,d16x0]
                 ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d15x0]
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 w (746) with d16x0|d16x0
                  ·linarith only[h.q.he.2,ya,hg,high.eq,d3x3,d5x0,d6x1,d7x0,d12x0,d14x0,d16x0]
                  ·rcases step53 r (421) with d17x0|d17x0
                   ·linarith only[h.q.he.2,high.w5,d1x0,d6x1,d7x0,d16x0,d17x0]
                   ·rcases splitGap53 h.q.hp (by decide) (210) with d18x0|d18x0
                    ·linarith only[h.q.he.2,d17x0,d18x0]
                    ·rcases step53 a (147) with d19x0|d19x0
                     ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,high.eq,d1x0,d2x0,d7x0,d8x0,d11x0,d13x0,d15x0,d18x0,d19x0]
                     ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,high.eq,high.w5,d1x0,d2x0,d5x0,d7x0,d8x0,d13x0,d15x0,d19x0]
                 ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d15x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,d6x1,d7x0,d13x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (71) with d14x0|d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ay,high.eq,d1x0,d2x0,d7x0,d10x0,d11x0,d12x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d15x0]
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 r (421) with d16x0|d16x0
                  ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d6x1,d7x0,d14x0,d16x0]
                  ·rcases splitGap53 h.q.hp (by decide) (210) with d17x0|d17x0
                   ·linarith only[h.q.he.2,d16x0,d17x0]
                   ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,high.w5,d1x0,d2x0,d7x0,d11x0,d12x0,d13x0,d15x0,d17x0]
                 ·linarith only[h.q.he.2,h.bi,d6x1,d7x0,d15x0]
         ·linarith only[d3x1,d7x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ie,lm,high.eq,high.w5,d1x0,d2x0,d5x0,d6x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ie,lm,high.eq,high.w5,d1x0,d2x0,d5x0,d6x3]
    ·rcases splitGap53 h.q.hp (by decide) (171) with d3x0|d3x0
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x2,d3x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d5x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d2x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,hg,high.eq,d2x2,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,hg,ie,lm,high.eq,d2x0,d2x2,d3x0,d5x1,d6x0]
     ·rcases step53 k (342) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (341) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (172) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x2,d7x0,d8x0]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d3x0,d6x0,d8x0]
         ·rcases step53 k (340) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (173) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x2,d9x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d7x0,d8x0,d10x0]
           ·rcases step53 k (339) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (174) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x2,d11x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d9x0,d10x0,d12x0]
             ·rcases step53 k (338) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (175) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x2,d13x0,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d11x0,d12x0,d14x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·rcases step53 r (411) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,ie,high.eq,d2x1,d2x2,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.pay.pos,uv,ay,ie,high.eq,d1x0,d2x0,d2x1,d5x0,d15x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d12x0,d13x0,d14x0]
              ·rcases h.fix with d13x0|⟨d13x0,d13x1,d13x2⟩
               ·linarith only[d2x1,d13x0]
               ·rcases h.cash67 with d14x0|⟨d14x0,d14x1⟩
                ·linarith only[d2x1,d14x0]
                ·rcases splitGap53 h.modT (by decide) (0) with d15x0|d15x0
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,d1x0,d2x0,d5x0,d12x0,d13x1,d14x1,d15x0,d16x0]
                  ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d10x0,d11x0,d16x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,ay,ie,high.eq,d1x0,d2x0,d5x0,d12x0,d13x1,d14x1,d16x0]
                  ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d10x0,d11x0,d16x0]
            ·rcases h.fix with d11x0|⟨d11x0,d11x1,d11x2⟩
             ·linarith only[d2x1,d11x0]
             ·rcases h.cash67 with d12x0|⟨d12x0,d12x1⟩
              ·linarith only[d2x1,d12x0]
              ·rcases splitGap53 h.modT (by decide) (0) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,d1x0,d2x0,d5x0,d10x0,d11x1,d12x1,d13x0,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d8x0,d9x0,d14x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,ay,ie,high.eq,d1x0,d2x0,d5x0,d10x0,d11x1,d12x1,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d8x0,d9x0,d14x0]
          ·rcases h.fix with d9x0|⟨d9x0,d9x1,d9x2⟩
           ·linarith only[d2x1,d9x0]
           ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
            ·linarith only[d2x1,d10x0]
            ·rcases splitGap53 h.modT (by decide) (0) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,d1x0,d2x0,d5x0,d8x0,d9x1,d10x1,d11x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d7x0,d12x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,ay,ie,high.eq,d1x0,d2x0,d5x0,d8x0,d9x1,d10x1,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d7x0,d12x0]
        ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
         ·linarith only[d2x1,d7x0]
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·linarith only[d2x1,d8x0]
          ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,d1x0,d2x0,d5x0,d6x0,d7x1,d8x1,d9x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d3x0,d4x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,ay,ie,high.eq,d1x0,d2x0,d5x0,d6x0,d7x1,d8x1,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d3x0,d4x0,d10x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,hg,ie,high.eq,d2x1,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d3x0,d4x0,d6x0]
      ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
       ·linarith only[d2x1,d5x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d2x1,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.pay.floor,ie,high.eq,d1x0,d2x0,d4x0,d5x1,d6x1,d7x0]
         ·rcases splitGap53 h.modT (by decide) (170) with d8x0|d8x0
          ·rcases step53 k (426) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d3x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,high.eq,high.w5,d1x0,d2x0,d5x1,d6x1,d7x0,d8x0,d9x0]
          ·rcases step53 p (644) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,d1x0,d2x0,d3x0,d6x1,d7x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith only[ay,d10x0,d11x0]
             ·rcases step53 r (344) with d12x0|d12x0
              ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d3x0,d10x0,d12x0]
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,um,ie,high.eq,high.w5,d1x0,d7x0,d8x0,d9x0,d12x0]
           ·rcases step53 k (426) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d3x0,d7x0,d10x0]
            ·rcases step53 p (646) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ay,ie,high.eq,d1x0,d2x0,d3x0,d6x1,d7x0,d11x0,d12x0]
              ·rcases step53 r (344) with d13x0|d13x0
               ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d3x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,um,ie,high.w5,d1x0,d5x1,d8x0,d9x0,d10x0,d13x0]
             ·rcases step53 w (685) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,hg,d3x0,d5x1,d8x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.bi,um,ie,high.w5,d1x0,d5x1,d8x0,d10x0,d11x0,d12x0]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,ut,av,cm,ie,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
