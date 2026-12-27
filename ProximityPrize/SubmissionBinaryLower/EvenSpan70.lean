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
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE64new69:EvenRules53 64 ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,ut,yn,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.so,un,ut,ue,yn,hg,hw,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d1x0,d2x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,hg,ie,d0x0,d1x0,d4x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d2x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,d2x0,d5x0,d5x3,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d4x0,d5x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d4x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d5x0,d6x0]
       ·rcases step53 k (5) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,un,ut,yn,hg,ie,hw,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,d6x0]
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
    ·rcases step53 i (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d1x0,d2x0,d3x0]
     ·rcases step53 w (77) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.b0,un,ut,yn,cm,hg,ie,la,high.eq,d0x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d1x0,d2x0,d4x0]
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 k (38) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,un,ut,yn,hg,ie,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,la,hw,high.eq,d1x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
      ·rcases step53 r (52) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d1x0,d2x0,d3x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,d0x0,d1x0,d4x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d1x0,d3x2]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 p (385) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x1]
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d9x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d7x0]
         ·rcases step53 r (44) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d5x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,d0x0,d2x0,d3x0,d4x0,d6x0,d7x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 p (367) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x1,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d0x0,d2x0,d5x1,d6x0,d7x0,d8x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d0x0,d2x0,d4x0,d6x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ya,ie,lm,high.w5,d0x0,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d7x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·rcases step53 w (85) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,d1x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,lm,high.eq,d0x0,d3x2,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·rcases step53 p (189) with d7x0|d7x0
         ·rcases step53 a (0) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d3x3,d5x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d6x0,d8x0]
         ·rcases step53 w (85) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,high.eq,d0x0,d5x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d6x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d0x0,d2x0,d3x1,d3x2,d4x0,d6x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases step53 a (2) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d4x1,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d4x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d5x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d0x0,d3x1,d5x0,d6x0]
       ·rcases step53 p (154) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d7x0]
         ·rcases step53 a (4) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d8x0,d9x0]
           ·rcases step53 r (46) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d4x3,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d11x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x1,d8x0]
          ·rcases step53 k (53) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d9x0]
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 p (156) with d11x0|d11x0
             ·rcases step53 a (4) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,d0x0,d2x0,d3x1,d4x3,d5x0,d9x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d10x0,d12x0]
             ·rcases step53 w (87) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d5x0,d7x0,d9x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,d0x0,d2x0,d3x1,d10x0,d12x0]
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d11x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·rcases step53 p (413) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d2x0,d3x3,d4x0,d6x0,d7x0]
         ·rcases step53 r (44) with d8x0|d8x0
          ·rcases step53 w (86) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,d3x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d6x0,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d2x0,d3x1,d4x0,d8x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases step53 k (52) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d5x0,d6x0,d7x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 w (88) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (23) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d6x0,d9x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·rcases step53 p (413) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,d2x0,d3x3,d4x0,d6x0,d7x0]
         ·rcases step53 r (44) with d8x0|d8x0
          ·rcases step53 w (86) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,d3x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d2x0,d6x0,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d2x0,d3x1,d4x0,d8x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases step53 k (52) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d5x0,d6x0,d7x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 w (88) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (23) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d6x0,d9x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (76) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,hw,high.eq,d0x1,d0x3,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,cm,hg,high.eq,d0x0,d0x1,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x4,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d0x1,d1x0,d2x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d0x1,d2x0,d2x1,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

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
theorem pay72PriceProofE6463x503tr2:EvenRules53 256 ⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,yn,ay,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ezr,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,d0x0,d1x1,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ya,erz,d1x1,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ya,erz,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kz,d0x0]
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
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,yn,hg,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,hg,d2x0,d3x0,d4x0]
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,yn,hg,d1x0,d3x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,re,ie,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,un,ut,yn,hg,d1x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,hw,d2x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,yn,hg,d2x0,d5x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,un,ut,yn,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,hg,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,un,ut,yn,hg,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·rcases step53 r (3) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,un,ut,yn,hg,hw,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,hg,hw,d4x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,un,ut,yn,hg,d1x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hw,d0x0,d5x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x3,d1x5,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x5,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,hg,d0x0,d1x0,d1x5,d4x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.floor,un,av,yn,rb,hg,ie,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,yn,hg,d0x0,d3x0,d3x3,d3x5,d4x0]
      ·linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.floor,un,ut,uv,av,yn,hg,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.floor,un,av,yn,rb,hg,ie,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,hw,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,yn,hg,d3x0,d4x0,d5x0,d5x3,d5x5]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.pay.pos,h.pay.pole.1,av,yn,ay,hg,hw,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hg,hw,d5x0]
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
   ·rcases splitGap53 h.q.hp (by decide) (101) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·rcases step53 w (307) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,ut,yn,cm,hg,la,high.eq,d1x0,d3x0]
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (102) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,d1x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,hg,high.eq,d1x0,d5x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·linarith only[d5x0,d6x0,d7x0]
         ·rcases step53 k (152) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d8x0]
          ·linarith only[h.q.he.2,h.pay.pos,un,yn,ay,cm,hg,high.eq,d0x0,d1x0,d4x0,d7x0,d8x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,um,ay,cm,hg,high.eq,d1x0,d5x0,d6x2]
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases step53 k (152) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d7x0]
         ·linarith only[h.q.hc,h.pay.pos,un,ut,yn,ie,high.eq,d0x0,d2x0,d4x0,d5x0,d6x0,d7x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,high.eq,d1x0,d6x0,d6x1]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[ay,d5x1,d6x0]
        ·rcases step53 r (205) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x0,d5x1,d7x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,d1x0,d4x0,d6x0,d7x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,cm,hg,high.eq,d1x0,d5x2]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.pay.floor,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pole.1,ut,yn,high.eq,high.w2,d1x0,d2x0,d3x1,d3x2,d3x3]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2,d4x3]
      ·rcases splitGap53 h.q.hp (by decide) (104) with d5x0|d5x0
       ·rcases step53 k (220) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (101) with d8x0|d8x0
          ·rcases step53 p (402) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (100) with d11x0|d11x0
             ·rcases step53 p (428) with d12x0|d12x0
              ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d11x0,d12x0]
              ·rcases step53 a (54) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (26) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (99) with d15x0|d15x0
                 ·rcases step53 p (454) with d16x0|d16x0
                  ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d15x0,d16x0]
                  ·rcases step53 a (50) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (98) with d19x0|d19x0
                     ·rcases step53 p (480) with d20x0|d20x0
                      ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d19x0,d20x0]
                      ·rcases step53 k (218) with d21x0|d21x0
                       ·rcases splitGap53 h.q.hp (by decide) (96) with d22x0|d22x0
                        ·rcases step53 p (532) with d23x0|d23x0
                         ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d22x0,d23x0]
                         ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d23x0]
                        ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d21x0,d22x0]
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d4x3,d19x0,d21x0]
                     ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d6x0,d18x0,d19x0]
                    ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d17x0,d18x0]
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d16x0,d17x0]
                 ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d6x0,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d13x0,d14x0]
               ·linarith only[h.q.he.2,hg,high.eq,high.w5,d7x0,d11x0,d13x0]
             ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d6x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d7x0,d9x0,d10x0]
          ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d6x0,d7x0,d8x0]
         ·linarith only[h.q.he.2,d0x0,d3x1,d7x0]
        ·rcases step53 p (324) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d4x3,d5x0,d6x0,d7x0]
         ·rcases step53 a (68) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d4x3,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d6x0,d7x0,d8x0]
       ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.hv.2,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
    ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d3x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·linarith only[d4x0,d5x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,yn,la,high.eq,d2x0,d2x1,d6x0,d8x0]
          ·rcases step53 r (512) with d9x0|d9x0
           ·linarith only[h.q.hi,h.q.hv.1,h.pay.pos,un,yn,high.w2,d2x0,d2x1,d3x0,d6x0,d8x0,d9x0]
           ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,un,ay,high.eq,d0x0,d2x0,d2x1,d6x0,d7x0,d8x0,d9x0]
         ·rcases step53 k (512) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ya,high.eq,d2x0,d2x1,d6x0,d7x0,d8x0,d9x0]
           ·rcases step53 k (511) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (7) with d11x0|d11x0
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ya,high.eq,d2x0,d2x1,d6x0,d7x0,d11x0]
             ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,d3x0,d10x0,d11x0]
            ·rcases step53 r (513) with d11x0|d11x0
             ·rcases step53 w (1025) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.pay.pos,un,d0x0,d2x0,d2x1,d3x0,d6x0,d7x0,d9x0,d10x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d11x0,d12x0]
             ·rcases splitGap53 h.q.hp (by decide) (256) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ay,high.eq,d2x0,d2x1,d6x0,d8x0,d12x0]
          ·rcases splitGap53 h.q.hp (by decide) (256) with d9x0|d9x0
           ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
            ·linarith only[d4x0,d10x0]
            ·linarith only[h.q.he.2,h.pay.pos,un,ya,lm,high.eq,d0x0,d2x0,d2x1,d7x0,d8x0,d9x0,d10x1]
           ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,un,ay,high.eq,high.w5,d0x0,d2x0,d2x1,d6x0,d9x0]
       ·rcases splitGap53 h.q.hp (by decide) (256) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,d2x0,d5x2,d6x0]
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·linarith only[d4x0,d7x0]
         ·rcases step53 T (3) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ay,high.eq,high.w5,d2x0,d2x1,d5x0,d6x0,d7x1,d8x0]
          ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,um,ay,high.eq,high.w5,d0x0,d2x0,d2x1,d6x0,d8x0]
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,la,high.eq,d2x0,d2x1,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
          ·linarith only[d6x0,d7x0,d8x0]
          ·rcases step53 r (512) with d9x0|d9x0
           ·linarith only[h.q.hi,h.q.hv.1,h.pay.pos,un,yn,high.w2,d2x0,d2x1,d3x0,d5x0,d8x0,d9x0]
           ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,un,yn,high.eq,d0x0,d2x0,d2x1,d4x0,d5x0,d8x0,d9x0]
         ·linarith only[d4x0,d7x2]
        ·rcases step53 r (512) with d7x0|d7x0
         ·linarith only[h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,yn,high.w2,d2x0,d2x1,d3x0,d5x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ut,yn,high.eq,d0x0,d2x0,d2x1,d4x0,d5x0,d7x0]
        ·rcases step53 w (1024) with d7x0|d7x0
         ·linarith only[h.q.hi,h.pay.pos,h.pay.pole.1,ut,yn,high.eq,d0x0,d2x0,d2x1,d3x0,d5x0,d6x2,d7x0]
         ·linarith only[high.eq,high.w5,d0x0,d2x0,d3x0,d4x0,d6x1,d7x0]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d6x1]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d6x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d4x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,high.eq,d2x0,d2x1,d4x1,d5x0,d6x0]
        ·linarith only[h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ie,high.eq,d0x0,d2x0,d2x1,d4x1,d4x2,d5x0,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d4x1,d5x0]
       ·rcases step53 k (512) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,high.eq,d2x0,d4x1,d4x2,d6x0,d7x0]
         ·rcases step53 k (511) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (7) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,d2x0,d4x2,d8x0,d9x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,d3x0,d8x0,d9x0]
          ·rcases step53 r (513) with d9x0|d9x0
           ·rcases step53 w (1025) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d2x1,d3x0,d5x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (256) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,d2x0,d2x1,d6x0,d10x0]
        ·rcases splitGap53 h.q.hp (by decide) (256) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·linarith only[h.q.he.2,lm,d2x0,d4x1,d7x0,d8x0]
          ·linarith only[h.q.he.2,h.pay.pos,h.pay.pole.1,ut,lm,high.eq,d0x0,d2x0,d2x1,d5x0,d6x0,d7x0,d8x0]
         ·rcases step53 w (1026) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,d0x0,d2x0,d2x1,d6x0,d7x0,d8x0]
          ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d2x1,d6x0,d8x0]
    ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,cm,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d0x4,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0,d3x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,high.eq,d0x0,d0x1,d0x5,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE2048new69 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hmin,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hmin,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,uv,hmin,hg,hw]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hmin,hg,la,high.eq,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,hmin,lm,la,high.eq,d0x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hmin,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hmin,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hmin,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hmin,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE512new69:EvenRules53 512 ⟨14225258,11112254,-10689023,5003962,3754514,-3606159,-4992514,0,1236553,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,un,ut,ezr,erz]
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
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d3x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,lm,high.eq,high.w5,d0x0,d2x0,d3x0]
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
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem payE128span:EvenRules53 128 ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩:=by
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
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,re,un,ut,hg,hw,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d1x2,d1x3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d0x0]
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
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,av,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,ya,ie,lm,high.w5,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 k (106) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.w5,d1x0,d2x0,d3x0,d4x0,d7x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,hg,la,high.eq,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (43) with d8x0|d8x0
          ·rcases step53 p (802) with d9x0|d9x0
           ·rcases step53 k (106) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d4x0,d7x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,lm,high.eq,high.w5,d1x0,d5x0,d6x1,d8x0,d9x0,d10x0]
           ·rcases step53 k (106) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d4x0,d7x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,lm,high.eq,high.w5,d1x0,d3x0,d5x0,d8x0,d10x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (43) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,un,ya,lm,high.w5,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0]
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·rcases step53 w (173) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d3x0,d4x0,d5x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,un,high.w5,d1x0,d3x0,d5x0,d9x0,d10x0,d11x0]
            ·rcases step53 k (107) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ie,high.w5,d1x0,d3x0,d4x0,d5x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,d1x0,d3x0,d4x0,d5x0,d11x0]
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
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0,d5x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0,d5x1]
       ·rcases step53 k (106) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d1x0,d2x1,d2x2,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d5x1,d6x0]
       ·rcases step53 k (106) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d1x0,d2x1,d2x2,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d5x1,d6x0]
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
        ·rcases step53 a (3) with d7x0|d7x0
         ·rcases step53 p (378) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x0,d4x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d6x0,d7x0,d9x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x0,d4x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d6x0,d7x0,d9x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (43) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d3x0,d4x1,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x1,d6x0,d9x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (43) with d8x0|d8x0
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d6x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x1,d3x0,d4x1,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,d1x0,d2x2,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (43) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d1x0,d3x0,d6x0,d7x0,d8x0]
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·rcases step53 w (173) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d3x0,d6x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x2,d9x0,d10x0,d11x0]
            ·rcases step53 k (107) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d3x0,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d6x0,d11x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (43) with d8x0|d8x0
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d6x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x1,d3x0,d4x1,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,d1x0,d2x2,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (43) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d1x0,d3x0,d6x0,d7x0,d8x0]
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·rcases step53 w (173) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d3x0,d6x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x2,d9x0,d10x0,d11x0]
            ·rcases step53 k (107) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d3x0,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d6x0,d11x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x1,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]
theorem payE256span:EvenRules53 256 ⟨404912557786,316053522266,-304099218419,142854740992,106013254705,-35337750235,-142102867966,0,35337750235,2000,0,6000,6000,0,0,0,0⟩:=by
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
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,re,un,ut,hg,hw,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d1x2,d1x3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d0x0]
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
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,cm,hg,la,high.eq,d0x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ya,ie,lm,high.w5,d0x0,d1x0,d3x0,d4x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,d0x0,d1x0,d3x0,d4x0,d7x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d3x4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w2,d0x0,d1x0,d2x1,d2x2]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,d0x0,d1x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d3x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d2x1,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,d0x0,d1x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d3x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d2x1,d3x0,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]
theorem payE512span:EvenRules53 512 ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,d0x0]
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
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,hg,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,un,ut,ue,hg,d2x0,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,re,un,ut,hg,hw,d1x0,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,hw,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d1x0,d4x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hg,d1x0,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d3x0,d4x0,d5x0,d5x3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d4x0]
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
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (204) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,ay,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases step53 a (2) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,high.eq,d0x0,d2x0,d3x0,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,high.eq,d3x0,d6x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 r (1024) with d3x0|d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (511) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,un,ie,lm,la,high.w2,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·rcases step53 i (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.pay.pole.1,un,lm,la,high.w2,d2x0,d2x1,d3x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,h.so,h.pay.pole.1,un,la,high.eq,d0x0,d2x0,d2x1,d4x1,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (511) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d2x0,d4x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x0,d4x1,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d4x1]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,av,high.eq,high.w5,d0x0,d2x0,d2x1,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,la,high.eq,d2x0,d2x1,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,un,ay,high.eq,d0x0,d2x0,d2x1,d3x0,d5x0,d6x0,d7x0]
        ·rcases step53 k (1024) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,un,ya,high.eq,d2x0,d2x1,d5x0,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,un,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d5x0,d8x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,un,high.w5,d0x0,d2x0,d2x1,d5x0,d7x0]
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,d0x0,d2x0,d2x1,d4x1,d4x2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d4x1,d5x0]
       ·rcases step53 k (1024) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,high.eq,d2x0,d4x1,d4x2,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d7x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.w5,d0x0,d2x0,d2x1,d6x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
