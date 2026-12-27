import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x781h32:EvenRules53 32 ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.oddLimit,re,un,ut,erz,d0x0,d1x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
    rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,kz,d1x0,ve,vr,vw,d2x0]
    ·linarith only[ya,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,uv,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,h.oddLimit,un,ut,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,h.oddLimit,un,ut,ue,hg,hw,d0x0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 w (-1) with d4x0|d4x0
      ·rcases step53 k (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d0x3,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d1x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,d0x3,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,ie,d0x0,d1x0,d2x0,d5x0]
     ·linarith only[h.q.hv.2,hw,d0x0,d2x0,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d3x0,d4x0]
     ·rcases step53 k (3) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x3,d1x0,d2x0,d5x0]
       ·linarith only[h.q.hv.2,hw,d0x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d5x0,d6x0]
       ·rcases step53 k (4) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d0x0,d0x3,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d6x0]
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
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,ya,cm,hg,la,high.eq,d0x0,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,av,ya,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 r (24) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (12) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0,d8x0]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d7x0]
         ·linarith only[h.q.hc,h.bi,un,ya,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d7x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·rcases step53 r (24) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d6x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (12) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·rcases step53 k (27) with d11x0|d11x0
             ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d2x0,d4x0,d10x0,d11x0]
            ·rcases splitGap53 h.q.hp (by decide) (13) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d12x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ya,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d4x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x1]
      ·rcases step53 k (26) with d5x0|d5x0
       ·linarith only[h.q.hv.1,ie,high.eq,d1x0,d2x0,d3x1,d3x2,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x0,d3x2,d5x0]
      ·rcases step53 k (26) with d5x0|d5x0
       ·linarith only[h.q.hv.1,ie,high.eq,d1x0,d2x0,d3x1,d3x2,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x0,d3x2,d5x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x0,d3x1,d4x1,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 r (24) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (12) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
            ·rcases step53 k (27) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d11x0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d2x0,d3x1,d4x1,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 r (24) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (12) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d10x0]
            ·rcases step53 k (27) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d11x0]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ya,lm,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ya,lm,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ya,cm,lm,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d1x0,d3x1]
   ·linarith only[ya,d0x1,d1x0]
