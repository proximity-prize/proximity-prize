import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x1045h64:EvenRules53 64 ⟨61962718944,19614952401,-29606339524,8499291166,6303900596,-6118975281,-8562011526,2258112930,2230349347,10,0,-3387169375,60333975,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,ut,uk,yn,erz,kz,kwz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,re,ut,uk,yn,hg,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ut,av,yn,ay,hg,hw,d1x0,d2x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x3,d1x5,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x5,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hg,ie,d0x0,d1x0,d1x5,d4x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,av,yn,ay,hg,ie,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,ut,av,yn,ay,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ut,av,yn,ay,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d0x0,d3x0,d3x3,d3x5,d4x0]
      ·linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,av,yn,ay,hg,ie,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,ut,av,yn,ay,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ut,av,yn,ay,hg,hw,d2x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d2x0,d5x0,d5x3,d5x5,d6x0]
        ·linarith only[h.q.hv.2,hw,d4x0,d5x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,av,yn,ay,hg,ie,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,ut,av,yn,ay,hg,hw,d5x0,d6x0]
       ·rcases step53 k (5) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ut,av,yn,ay,hg,hw,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,ut,av,yn,ay,hg,hw,d6x0]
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
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,yn,cm,hg,la,high.eq,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases step53 k (38) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,yn,hg,d1x0,d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,d0x0,d1x0,d3x0,d4x0,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[ay,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,d0x0,d1x0,d2x0,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ay,hg,high.eq,d1x0,d2x0,d5x2]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,yn,ie,la,hw,high.eq,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d2x0,d4x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·linarith only[d1x0,d4x0,d5x0]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d4x0,d6x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,yn,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,yn,ay,lm,high.eq,d0x0,d1x0,d3x0,d5x0,d7x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 a (0) with d7x0|d7x0
         ·rcases step53 r (42) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d4x1,d8x0]
          ·linarith only[high.eq,d2x0,d3x0,d6x0,d7x0,d8x0]
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x2,d5x0,d7x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ya,hg,high.eq,d0x0,d1x0,d4x2,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x2,d5x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x0,d4x1,d5x0]
       ·rcases step53 r (43) with d6x0|d6x0
        ·rcases step53 p (189) with d7x0|d7x0
         ·rcases step53 a (0) with d8x0|d8x0
          ·linarith only[h.q.he.2,lm,high.eq,d0x0,d3x0,d4x1,d4x3,d5x0,d7x0,d8x0]
          ·linarith only[h.q.he.2,hg,lm,d0x0,d4x1,d6x0,d8x0]
         ·rcases step53 w (85) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,yn,hg,high.eq,d0x0,d1x0,d5x0,d8x0]
          ·linarith only[h.q.he.2,lm,high.eq,d0x0,d3x0,d4x1,d6x0,d8x0]
        ·rcases h.highCash64 high.toHigh53 with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
         ·linarith only[d4x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,high.eq,d0x0,d3x0,d4x2,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d7x1,d7x2]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith only[h.q.he.2,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,high.w5,d0x0,d1x0,d3x0,d5x0,d8x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d4x1,d5x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d5x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x2,d7x0,d8x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,lm,high.eq,d0x0,d1x0,d3x0,d4x2,d5x0,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d4x1,d5x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ie,lm,high.eq,d2x0,d3x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d5x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x2,d7x0,d8x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,lm,high.eq,d0x0,d1x0,d3x0,d4x2,d5x0,d6x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,lm,la,high.eq,d0x0,d1x0,d3x0,d3x1]
     ·rcases step53 w (256) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d3x0,d5x0]
       ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,yn,lm,d0x0,d1x0,d3x0,d3x1,d4x0,d5x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ay,lm,high.eq,d0x0,d1x0,d3x0,d3x1,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,lm,la,high.eq,d0x0,d1x0,d3x1]
   ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d1x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 k (43) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,um,ay,hg,high.eq,d0x0,d1x1,d1x2,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d3x0,d4x0,d5x0]
      ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
       ·linarith only[d1x1,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d7x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x0,d3x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,um,ay,lm,high.eq,d0x0,d1x1,d2x0,d3x0,d6x0,d8x0]
        ·rcases step53 r (45) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[hg,high.eq,d1x2,d4x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,ya,lm,high.w5,d0x0,d1x1,d3x0,d6x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (22) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·rcases step53 w (88) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,d0x0,d1x1,d3x0,d4x0,d6x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,um,ay,high.eq,d0x0,d1x1,d3x0,d7x0,d8x0,d10x0,d11x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,d0x0,d1x1,d3x0,d4x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,um,hg,d0x0,d1x1,d7x0,d8x0,d9x0,d10x0,d11x0]
           ·rcases step53 k (44) with d10x0|d10x0
            ·rcases h.cash67 with d11x0|⟨d11x0,d11x1⟩
             ·linarith only[d1x1,d11x0]
             ·rcases step53 r (46) with d12x0|d12x0
              ·linarith only[h.q.hv.1,ie,high.w5,d3x0,d8x0,d9x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d13x0|d13x0
               ·linarith only[ay,high.eq,d3x0,d9x0,d12x0,d13x0]
               ·rcases step53 b (0) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,um,ay,high.eq,d1x1,d3x0,d9x0,d10x0,d14x0,d15x0]
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d8x0,d10x0,d15x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.bi,um,ay,high.eq,d0x0,d1x1,d3x0,d4x0,d9x0,d14x0,d15x0]
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d8x0,d10x0,d15x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d3x0,d8x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·rcases h.cash67 with d13x0|⟨d13x0,d13x1⟩
               ·linarith only[d1x1,d13x0]
               ·rcases step53 p (48) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d9x0,d10x0,d12x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,ya,ie,high.eq,high.w5,d0x0,d1x0,d3x0,d11x0,d12x0,d13x1,d14x0,d15x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d9x0,d10x0,d12x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.2,h.bi,um,ya,high.eq,high.w5,d0x0,d1x1,d3x0,d11x0,d12x0,d15x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[ay,high.eq,d3x0,d9x0,d10x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,ay,high.eq,d0x0,d1x1,d3x0,d12x0,d13x0,d14x0]
               ·rcases step53 p (32) with d14x0|d14x0
                ·rcases h.cash67 with d15x0|⟨d15x0,d15x1⟩
                 ·linarith only[d1x1,d15x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ay,high.eq,d0x0,d1x0,d3x0,d10x0,d14x0,d15x1,d16x0]
                  ·linarith only[h.q.hc,h.bi,h.pay.floor,ay,ie,high.eq,high.w5,d0x0,d1x0,d3x0,d12x0,d14x0,d15x1,d16x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,d0x0,d1x1,d3x0,d9x0,d10x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,ya,high.eq,high.w5,d0x0,d1x1,d3x0,d13x0,d15x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,um,ay,high.eq,high.w5,d0x0,d1x1,d1x2,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,um,ay,high.eq,high.w5,d0x0,d1x1,d1x2,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,um,ay,cm,high.eq,high.w5,d0x0,d1x1,d1x2,d3x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 r (52) with d2x0|d2x0
    ·linarith only[hg,high.eq,d0x1,d0x3,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (1) with d4x0|d4x0
      ·linarith only[hg,hw,high.eq,d0x1,d0x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,d0x0,d0x1,d0x5,d2x0,d3x0,d4x0]
     ·linarith only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
     ·linarith only[hw,high.eq,d0x1,d0x3,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d0x4,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,d0x0,d0x1,d0x5,d1x0,d2x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,d0x0,d0x1,d0x5,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
