import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x757h32:EvenRules53 32 ⟨233979526530,30036126392,-400472138467,121300362699,78935728534,-23435075389,-112679138830,18725364100,23849893854,10,0,-35597070228,848207729,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,av,ay,ezr,d0x0,d1x0,d2x0]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,yn,ezr,erz,d0x0,d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases step53 r (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,yn,d0x0,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.he.1,d7x0,d8x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,ay,az,d0x0,d2x0,d4x0,d5x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,d0x0,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,yn,ay,ez,erz,az,d0x0,d2x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,ezr,d0x0,d2x0,d5x0,d5x2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
       linarith only[d1x0,d4x4]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,re,ut,yn,d0x0,d1x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,re,ut,yn,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.bi,ut,ay,erz,d0x0,d1x0,d1x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,h.so,ut,ay,ez,d0x0,d1x0,d1x1,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,d0x0,d1x1,d3x0,d3x1,d3x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,d0x0,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,d0x0,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,d0x0,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,d0x0,d1x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,d0x0,d1x0,d1x1,d1x2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,ut,yn,ay,ezr,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,uk,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 w (1) with d4x0|d4x0
      ·rcases step53 k (-1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (-1) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pole.1,yn,hg,d1x0,d2x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hs,re,ie,d4x0,d5x0,d6x0]
       ·rcases step53 b (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hi,h.so,h.pay.pole.1,re,yn,hg,hw,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,re,yn,hg,ie,d1x0,d2x0,d4x0,d5x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,hg,ie,d2x0,d3x0,d5x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d3x0]
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·linarith only[d2x1,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,uk,ay,hg,d1x0,d2x0,d2x1,d2x2,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x3,d1x5,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x5,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,hg,d1x0,d1x5,d2x0,d3x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,ut,av,yn,ay,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,ut,av,yn,ay,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d0x0,d3x0,d3x3,d3x5,d4x0]
      ·linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,ut,av,yn,ay,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,ut,av,yn,ay,hg,hw,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,hg,ie,d3x0,d4x0,d5x0,d5x3,d5x5]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ut,av,yn,ay,hg,ie,hw,d4x0]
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
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·linarith only[d1x0,d2x0,d3x0]
     ·rcases step53 r (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,yn,cm,hg,high.w2,d1x0,d3x0,d4x0,d5x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.he.2,d4x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 k (21) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (12) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,yn,hg,la,high.eq,d1x0,d3x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,ie,high.eq,d1x0,d3x0,d5x0,d9x0,d10x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d5x0,d6x0,d8x0,d9x0]
          ·rcases step53 r (22) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.ha,hg,high.eq,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,ay,ie,lm,high.eq,d0x0,d1x0,d3x0,d5x0,d6x0,d9x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,yn,ay,high.eq,d0x0,d1x0,d3x0,d5x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,ay,high.eq,high.w5,d0x0,d1x0,d3x0,d5x0,d7x0,d9x0,d10x0]
         ·rcases step53 k (21) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (11) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d5x0,d6x0,d8x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ya,hg,high.eq,d1x0,d3x0,d7x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d5x0,d8x0,d9x0,d10x0]
          ·rcases h.cash67 with d9x0|⟨d9x0,d9x1⟩
           ·linarith only[d2x0,d9x0]
           ·rcases step53 r (23) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[ya,hg,high.eq,d7x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,ya,ie,lm,high.w5,d0x0,d1x0,d3x0,d5x0,d7x0,d11x0]
            ·rcases splitGap53 h.q.hp (by decide) (11) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases step53 w (46) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ay,high.eq,d0x0,d1x0,d3x0,d5x0,d7x0,d8x0,d13x0]
               ·linarith only[h.q.hc,h.bi,ay,ie,high.eq,high.w5,d0x0,d1x0,d3x0,d5x0,d11x0,d12x0,d13x0]
              ·rcases step53 k (22) with d13x0|d13x0
               ·rcases step53 r (25) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d5x0,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d14x0,d15x0]
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d16x0|d16x0
                  ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,d5x0,d12x0,d13x0,d15x0,d16x0]
                  ·rcases splitMultiple53 hb0 (by decide) (2) with d17x0|d17x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,ay,high.eq,d1x0,d3x0,d5x0,d12x0,d13x0,d17x0]
                   ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d5x0,d13x0,d15x0,d17x0]
               ·rcases step53 r (25) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d5x0,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d14x0,d15x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,ay,high.eq,d0x0,d1x0,d3x0,d5x0,d12x0,d13x0,d16x0]
                  ·linarith only[h.q.hc,h.q.hv.2,h.bi,ay,ie,high.eq,high.w5,d0x0,d1x0,d3x0,d5x0,d15x0,d16x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,yn,ie,lm,la,high.eq,d0x0,d1x0,d3x0,d5x0,d5x1]
       ·rcases splitGap53 h.q.hp (by decide) (31) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d5x0,d6x0]
        ·rcases step53 a (2) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
          ·rcases step53 r (64) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.bi,yn,ie,lm,la,high.w2,d1x0,d3x0,d5x0,d5x1,d6x0,d9x0]
           ·rcases splitMultiple53 hb0 (by decide) (7) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,yn,ie,la,high.eq,d1x0,d3x0,d5x0,d5x1,d10x0]
            ·linarith only[h.q.he.2,h.q.hi,h.bi,ay,high.eq,d0x0,d1x0,d3x0,d5x0,d5x1,d8x0,d9x0,d10x0]
          ·rcases step53 r (64) with d9x0|d9x0
           ·linarith only[h.q.hv.1,ya,ie,lm,d5x0,d6x0,d8x0,d9x0]
           ·rcases step53 k (63) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ya,high.eq,d1x0,d3x0,d5x0,d5x1,d8x0,d10x0]
            ·linarith only[h.q.he.2,h.bi,h.so,high.eq,d0x0,d1x0,d3x0,d5x0,d5x1,d7x0,d8x0,d9x0,d10x0]
         ·rcases step53 w (129) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,ay,high.eq,d0x0,d1x0,d3x0,d5x0,d5x1,d7x0,d8x0]
          ·rcases step53 r (65) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,d7x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (32) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·linarith only[h.q.hv.2,h.bi,h.so,ay,ie,high.eq,high.w5,d0x0,d1x0,d3x0,d5x0,d5x1,d10x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,yn,cm,ie,lm,la,high.eq,d0x0,d1x0,d3x0,d5x1]
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (12) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,yn,cm,hg,la,high.eq,d1x0,d3x0,d4x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,high.eq,d1x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,yn,ie,la,hw,high.eq,d1x0,d3x0,d5x0,d5x1]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d3x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d3x0,d5x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d1x0,d2x1,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,la,high.eq,d0x0,d1x0,d2x1,d4x0,d4x1]
      ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases step53 r (64) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,yn,ie,lm,la,high.w2,d1x0,d4x0,d4x1,d5x0,d7x0]
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,ie,la,high.eq,d1x0,d4x0,d4x1,d8x0]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,d0x0,d1x0,d4x0,d4x1,d6x0,d7x0,d8x0]
        ·rcases step53 k (63) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ya,high.eq,d1x0,d4x0,d4x1,d6x0,d7x0]
         ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,high.eq,d0x0,d1x0,d2x1,d2x2,d4x0,d4x1,d5x0,d6x0,d7x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,la,high.eq,d0x0,d1x0,d2x1,d4x1]
    ·rcases step53 b (0) with d3x0|d3x0
     ·rcases step53 r (21) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x0,d2x1,d4x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.he.2,d4x0,d6x0]
        ·rcases step53 a (2) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
          ·linarith only[h.q.hi,ay,high.eq,d0x0,d2x1,d2x2,d5x0,d6x0,d8x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,high.eq,d0x0,d1x0,d2x1,d3x0,d5x0,d6x0,d7x0,d8x0,d9x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ay,hg,high.eq,d1x0,d2x2,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ay,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d5x0,d7x0,d8x0]
       ·linarith only[h.q.he.2,h.so,h.pay.pole.1,yn,lm,la,high.eq,d0x0,d1x0,d2x1,d3x0,d5x0,d5x1]
       ·rcases step53 a (0) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.pay.pole.1,yn,lm,la,high.eq,d0x0,d1x0,d2x1,d3x0,d5x0,d5x1,d6x0]
        ·linarith only[h.q.he.2,h.so,h.pay.pole.1,yn,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d5x0,d5x1,d6x0]
       ·linarith only[h.q.he.2,h.so,h.pay.pole.1,yn,cm,lm,la,high.eq,d0x0,d1x0,d2x1,d3x0,d5x1]
     ·linarith only[h.q.he.2,h.bi,d0x0,d2x1,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d2x1,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (21) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,d2x1,d5x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d6x0,d7x0]
        ·rcases step53 r (22) with d7x0|d7x0
         ·linarith only[h.q.hv.1,hg,ie,lm,high.eq,d2x1,d3x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[ay,high.eq,d2x1,d4x0,d5x0,d7x0,d8x0]
          ·linarith only[h.q.he.1,ay,high.eq,d2x1,d4x0,d5x0,d8x0]
       ·rcases step53 k (21) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d2x1,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d6x0,d7x0]
        ·rcases step53 r (23) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.1,hg,high.eq,d2x1,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ya,ie,lm,high.w5,d0x0,d1x0,d4x0,d5x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·rcases step53 w (46) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.1,hg,high.eq,d2x1,d6x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d8x0,d9x0,d10x0]
           ·rcases step53 k (22) with d10x0|d10x0
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,d4x0,d9x0,d10x0,d12x0,d13x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d2x1,d10x0,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d10x0,d12x0,d14x0]
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ay,hg,ie,high.eq,d1x0,d2x1,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d12x0,d13x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,lm,high.eq,d1x0,d2x1,d4x0,d4x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d5x0]
       ·rcases step53 k (63) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d2x1,d4x0,d5x0,d6x0]
        ·rcases step53 w (129) with d7x0|d7x0
         ·linarith only[h.bi,h.so,h.pay.pole.1,ya,ie,high.eq,d0x0,d1x0,d2x1,d4x0,d4x1,d5x0,d7x0]
         ·rcases step53 r (65) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d4x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (32) with d9x0|d9x0
           ·linarith only[h.q.he.2,d8x0,d9x0]
           ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d4x1,d9x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,cm,ie,lm,high.eq,d1x0,d2x1,d4x1]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d2x1,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (21) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,d2x1,d5x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d6x0,d7x0]
        ·rcases step53 r (22) with d7x0|d7x0
         ·linarith only[h.q.hv.1,hg,ie,lm,high.eq,d2x1,d3x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[ay,high.eq,d2x1,d4x0,d5x0,d7x0,d8x0]
          ·linarith only[h.q.he.1,ay,high.eq,d2x1,d4x0,d5x0,d8x0]
       ·rcases step53 k (21) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d2x1,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d6x0,d7x0]
        ·rcases step53 r (23) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.1,hg,high.eq,d2x1,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ya,ie,lm,high.w5,d0x0,d1x0,d4x0,d5x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·rcases step53 w (46) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.1,hg,high.eq,d2x1,d6x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d8x0,d9x0,d10x0]
           ·rcases step53 k (22) with d10x0|d10x0
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,d4x0,d9x0,d10x0,d12x0,d13x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d2x1,d10x0,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d10x0,d12x0,d14x0]
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ay,hg,ie,high.eq,d1x0,d2x1,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d12x0,d13x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,lm,high.eq,d1x0,d2x1,d4x0,d4x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d5x0]
       ·rcases step53 k (63) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d2x1,d4x0,d5x0,d6x0]
        ·rcases step53 w (129) with d7x0|d7x0
         ·linarith only[h.bi,h.so,h.pay.pole.1,ya,ie,high.eq,d0x0,d1x0,d2x1,d4x0,d4x1,d5x0,d7x0]
         ·rcases step53 r (65) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d4x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (32) with d9x0|d9x0
           ·linarith only[h.q.he.2,d8x0,d9x0]
           ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d4x1,d9x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,cm,ie,lm,high.eq,d1x0,d2x1,d4x1]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·linarith only[d1x1,d2x0]
    ·rcases step53 r (22) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d1x2,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ay,hg,high.eq,d1x1,d1x2,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0,d6x0]
       ·rcases step53 k (21) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d6x0,d8x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ya,hg,high.eq,d1x1,d5x0,d8x0]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d6x0,d7x0,d8x0]
        ·rcases step53 r (23) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[hg,high.eq,d1x2,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,um,ie,lm,high.eq,d0x0,d1x1,d4x0,d5x0,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·rcases step53 w (46) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,d0x0,d1x1,d4x0,d5x0,d6x0,d10x0]
            ·linarith only[h.q.hc,h.bi,um,ay,ie,high.eq,high.w5,d0x0,d1x1,d4x0,d8x0,d9x0,d10x0]
           ·rcases step53 k (22) with d10x0|d10x0
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,d4x0,d9x0,d10x0,d12x0,d13x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,um,ay,high.eq,d1x1,d4x0,d9x0,d10x0,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d10x0,d12x0,d14x0]
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,um,ay,high.eq,d0x0,d1x1,d4x0,d9x0,d10x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,um,ay,ie,high.eq,high.w5,d0x0,d1x1,d4x0,d12x0,d13x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,lm,high.eq,d0x0,d1x1,d1x2,d4x0,d4x1]
      ·rcases step53 w (129) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,high.eq,d0x0,d1x1,d1x2,d4x0,d4x1,d5x0]
       ·rcases step53 p (3) with d6x0|d6x0
        ·rcases step53 r (65) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,d1x2,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (32) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·linarith only[h.q.hv.2,h.bi,h.so,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x1,d4x0,d4x1,d6x0,d8x0]
        ·rcases step53 r (65) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,d1x2,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (32) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·linarith only[h.q.hv.2,h.bi,h.so,um,ay,ie,high.eq,high.w5,d0x0,d1x1,d4x0,d4x1,d8x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,cm,lm,high.eq,d0x0,d1x1,d1x2,d4x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,d0x0,d0x1,d0x5,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
