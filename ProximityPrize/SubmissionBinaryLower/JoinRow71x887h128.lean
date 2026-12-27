import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x887h128:EvenRules53 128 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,re,un,ut,hg,d1x0,d2x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,hw,d1x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.oddLimit,un,ut,hg,hw,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hg,hw,d0x0,d2x0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d0x3,d1x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,ie,hw,d0x0,d1x0,d3x0]
   ·linarith only[ya,d0x1,d1x0]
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
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ya,cm,hg,lm,high.w2,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ya,cm,hg,lm,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases step53 k (85) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·rcases step53 r (102) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.so,un,ut,hg,ie,la,high.eq,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hg,d4x0,d6x0,d7x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d3x0,d5x0,d6x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d6x0]
      ·linarith only[ya,d2x0,d4x0]
     ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d0x0,d3x0,d3x1]
     ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d0x0,d3x0,d3x1]
     ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,ya,cm,lm,la,high.eq,d0x0,d3x1]
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,cm,hg,high.eq,d2x1,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,d0x0,d2x2,d3x0,d4x0]
      ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,ie,high.eq,d2x1,d2x2,d4x0,d4x1]
      ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,ie,high.eq,d2x1,d2x2,d4x0,d4x1]
      ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,d2x1,d2x2,d4x1]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d2x0,d3x0]
     ·rcases step53 w (171) with d4x0|d4x0
      ·rcases step53 k (85) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d1x0,d2x2,d4x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d2x2,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,cm,hg,high.eq,d0x0,d2x1,d4x0,d6x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,hg,high.eq,d2x2,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d3x1,d3x2,d4x0,d5x0,d6x0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d2x1,d3x1,d3x2,d5x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,d0x0,d2x1,d3x1,d3x2,d5x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,d0x0,d2x1,d3x1,d3x2,d5x1]
     ·rcases step53 a (2) with d4x0|d4x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d3x1,d4x0,d5x0,d6x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x1,d5x0,d5x1]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x1,d5x0,d5x1]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,lm,high.eq,d0x0,d2x1,d5x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ay,hg,high.eq,d2x2,d5x0,d6x0]
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d3x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,d0x0,d4x0,d5x0,d7x0,d7x1]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,d0x0,d4x0,d5x0,d7x0,d7x1]
         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,lm,high.eq,high.w5,d0x0,d4x0,d5x0,d7x1]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith only[h.q.he.2,ya,hg,lm,d0x0,d3x1,d5x0,d6x0]
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·rcases step53 w (173) with d8x0|d8x0
          ·rcases step53 k (86) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ay,hg,high.eq,d2x2,d11x0,d12x0]
              ·linarith only[ie,lm,high.w5,d3x1,d4x0,d6x0,d8x0,d9x0,d12x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d8x0,d12x0]
              ·linarith only[ie,lm,high.w5,d3x1,d4x0,d6x0,d8x0,d9x0,d12x0]
            ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d2x2,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d3x1,d6x0,d8x0,d10x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d9x0|d9x0
           ·rcases step53 k (86) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,d3x1,d8x0,d10x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ay,d2x2,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d0x0,d3x1,d6x0,d7x0,d8x0,d9x0,d11x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d0x0,d3x1,d9x0,d10x0]
            ·rcases step53 k (87) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x2,d11x0,d13x0]
               ·linarith only[h.q.hv.1,h.q.hv.2,high.w5,d3x1,d7x0,d10x0,d11x0,d13x0]
              ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d12x0]
             ·rcases splitGap53 h.q.hp (by decide) (45) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.he.2,d8x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d3x1,d7x0,d10x0,d13x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ay,d2x2,d8x0,d11x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d3x1,d7x0,d12x0,d13x0,d14x0]
               ·rcases step53 k (88) with d14x0|d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d2x2,d14x0,d16x0]
                  ·linarith only[h.q.hv.1,h.q.hv.2,high.w5,d3x1,d7x0,d12x0,d14x0,d16x0]
                 ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d15x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,hg,high.eq,d2x2,d15x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d3x1,d7x0,d13x0,d15x0]
         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d3x1,d5x0,d7x0,d7x1]
         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d3x1,d5x0,d7x0,d7x1]
         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,high.w5,d0x0,d3x1,d5x0,d7x1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,ya,cm,hg,ie,hw,high.eq,d3x1,d4x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d4x0,d5x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 p (809) with d8x0|d8x0
          ·rcases step53 r (88) with d9x0|d9x0
           ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d6x0,d7x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d3x3,d4x0,d5x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d3x3,d4x0,d5x0,d8x0,d10x0]
          ·rcases step53 w (173) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d3x1,d4x0,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d4x0,d5x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d4x0,d5x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (45) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d4x0,d5x0,d11x0,d12x0]
              ·rcases step53 k (107) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d5x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d4x0,d5x0,d13x0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x1,d3x1,d5x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x1,d3x1,d5x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,lm,high.eq,d0x0,d2x1,d3x1,d5x1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,ya,cm,hg,ie,hw,high.eq,d3x1,d4x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d4x0,d5x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 p (809) with d8x0|d8x0
          ·rcases step53 r (88) with d9x0|d9x0
           ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d6x0,d7x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d3x3,d4x0,d5x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d3x3,d4x0,d5x0,d8x0,d10x0]
          ·rcases step53 w (173) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d3x1,d4x0,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d4x0,d5x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d4x0,d5x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (45) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d4x0,d5x0,d11x0,d12x0]
              ·rcases step53 k (107) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d5x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d4x0,d5x0,d13x0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x1,d3x1,d5x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x1,d3x1,d5x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,lm,high.eq,d0x0,d2x1,d3x1,d5x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d1x0,d3x1]
   ·linarith only[ya,d0x1,d1x0]
