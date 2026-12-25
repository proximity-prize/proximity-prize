import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE64gapx65:EvenRules53 64 ⟨150060278,70023347,-78564244,38028665,25455351,-8098853,-36150847,-2180087,8818279,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,h.oddLimit,un,ut,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,re,un,ut,hg,hw,d1x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.oddLimit,un,ut,hg,hw,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hg,hw,d0x0,d2x0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d0x3,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d2x0]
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
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,cm,hg,la,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ay,ie,high.eq,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,un,ut,ie,la,hw,high.eq,d0x0,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
   ·rcases step53 r (52) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,hg,d0x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d3x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,d1x1]
theorem capE64spreadx65:EvenRules53 64 ⟨500000450,425886913,-499999900,209661696,157816877,-115074121,-210776955,7301185,54075937,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,un,ut,yn,erz,kz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.b0,h.so,re,un,ut,yn,hg,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,re,un,ut,yn,hg,hw,d1x0,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,yn,hg,hw,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,yn,hg,hw,d1x0,d3x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d2x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,ie,d1x0,d2x0,d3x0,d3x3]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,d2x0]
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
   ·rcases step53 w (77) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d1x0,d3x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d3x0,d5x0]
       ·linarith only[h.q.he.2,h.q.ha,h.bi,un,ut,yn,cm,hg,high.eq,d0x0,d2x0,d4x0,d5x0]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,un,ut,yn,cm,hg,d0x0,d2x0,d3x0]
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,un,ay,cm,hg,high.eq,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,la,high.eq,d1x0,d4x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d1x0,d3x1,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d1x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d1x0,d3x2]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·rcases step53 r (42) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d3x1,d7x0]
         ·linarith only[high.eq,d1x0,d2x0,d5x0,d6x0,d7x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,lm,high.eq,d0x0,d3x2,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0]
       ·rcases step53 r (43) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hi,high.eq,d0x0,d2x0,d3x2,d4x0,d6x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases step53 a (2) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d4x1,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith only[h.q.he.2,hg,lm,d0x0,d3x1,d4x1,d8x0]
          ·linarith only[h.q.hi,d0x0,d3x1,d5x0,d8x0]
        ·linarith only[h.q.he.2,hg,lm,d0x0,d3x1,d5x0,d6x0]
       ·rcases step53 p (154) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.he.2,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d7x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d8x0]
          ·rcases step53 r (45) with d9x0|d9x0
           ·rcases step53 a (4) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.eq,d0x0,d2x0,d3x1,d4x3,d5x0,d6x0,d8x0,d10x0]
            ·linarith only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d9x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases step53 a (7) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d12x0|d12x0
              ·linarith only[ay,d11x0,d12x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,d0x0,d3x1,d13x0]
               ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d12x0,d13x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hi,d0x0,d3x1,d8x0]
          ·rcases step53 k (53) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d9x0]
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 p (156) with d11x0|d11x0
             ·rcases step53 a (4) with d12x0|d12x0
              ·linarith only[h.q.he.2,high.eq,d0x0,d2x0,d3x1,d4x3,d5x0,d9x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d10x0,d12x0]
             ·rcases step53 w (87) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d5x0,d7x0,d9x0,d12x0]
              ·linarith only[h.q.he.2,high.w5,d0x0,d2x0,d3x1,d10x0,d12x0]
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d8x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0,d12x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·linarith only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d3x2,d4x0,d6x0,d7x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases step53 k (52) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·rcases step53 w (88) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d3x2,d4x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d2x0,d5x0,d8x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 w (88) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d5x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d10x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·linarith only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d3x3,d4x0,d5x0,d6x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ie,lm,high.eq,d1x0,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d8x0]
          ·linarith only[ay,high.eq,d2x0,d3x1,d4x0,d7x0,d8x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d3x2,d4x0,d6x0,d7x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases step53 k (52) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d7x0]
         ·rcases step53 w (88) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d3x2,d4x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d2x0,d5x0,d8x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 w (88) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d2x0,d5x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d2x0,d3x2,d6x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d10x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,yn,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 w (256) with d3x0|d3x0
     ·linarith only[h.q.hi,h.b0,h.so,un,ut,yn,lm,la,high.eq,d0x0,d2x0,d2x1,d3x0]
     ·rcases step53 k (128) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.b0,h.so,un,ut,ay,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,un,ut,ay,lm,high.eq,high.w5,d0x0,d2x0,d2x1,d4x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,yn,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
