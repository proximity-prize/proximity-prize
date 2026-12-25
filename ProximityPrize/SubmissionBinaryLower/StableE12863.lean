import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableE128_0_63:EvenRules53 128 ⟨120618320,10299356,-104591076,50107067,35313432,-11408862,-48691922,8229337,11794156,50,0,20000000500,113243,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,un,yn,ezr,d0x0,d1x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,yn,ez,d0x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,ut,yn,d0x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,d0x0,d1x1,d3x0,d3x1,d3x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·rcases step53 w (1) with d1x0|d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,yn,hg,d3x0]
     ·linarith only[h.q.hv.1,h.q.hs,re,ie,d1x0,d2x0,d3x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 b (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.so,un,ut,ue,yn,hg,hw,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.bi,re,un,ut,yn,hg,ie,d1x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,hg,d0x0,d3x0,d3x2,d3x5]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hg,ie,d0x0,d2x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hg,hw,d0x0]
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
  ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,av,ay,cm,hg,ie,lm,la,high.eq,d0x0]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (154) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,d2x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,yn,cm,hg,ie,la,hw,high.eq,d4x0]
      ·rcases step53 k (76) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,ie,d2x0,d3x0,d4x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,yn,cm,hg,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,hg,high.eq,d1x0,d6x0,d6x1,d6x5]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 k (76) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[high.eq,d1x0,d2x0,d3x0,d5x1,d5x3]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,yn,ie,la,hw,high.eq,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,la,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases step53 r (256) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ie,lm,la,high.w2,d2x0,d2x1,d3x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ie,la,high.eq,d2x0,d2x1,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w2,d2x0,d2x1,d4x0,d5x0,d6x0]
      ·rcases step53 k (255) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,high.eq,d2x0,d2x1,d4x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,high.eq,d0x1,d0x2,d2x0,d2x1,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[ya,d4x0,d6x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,la,high.eq,d0x1,d0x2,d2x1]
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
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,hg,high.eq,d0x2,d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,lm,high.eq,d0x1,d1x0,d2x0,d4x0,d5x0,d6x0]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,d0x1,d1x0,d2x0,d4x1]
    ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,d0x1,d3x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.1,ay,hg,high.eq,d0x1,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·linarith only[ie,high.w2,d0x1,d5x0,d5x1]
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
      ·rcases step53 w (173) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.1,hg,high.eq,d0x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,high.eq,high.w5,d0x2,d2x0,d3x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d2x0,d5x0,d6x0]
        ·rcases step53 w (174) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.1,hg,high.eq,d0x1,d4x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x2,d2x0,d6x0,d7x0,d8x0]
         ·rcases step53 k (86) with d8x0|d8x0
          ·rcases step53 r (89) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,d2x0,d7x0,d8x0,d10x0,d11x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d8x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d8x0,d10x0,d12x0]
          ·rcases step53 r (89) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,hg,ie,hw,high.eq,d0x1,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x2,d2x0,d10x0,d11x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d3x0]
     ·rcases step53 k (255) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d0x1,d2x0,d3x0,d4x0]
      ·rcases step53 r (257) with d5x0|d5x0
       ·rcases step53 w (513) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ya,ie,high.eq,d0x1,d2x0,d2x1,d3x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
        ·linarith only[h.q.he.2,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d2x0,d2x1,d6x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,ie,lm,high.eq,d0x1,d2x1]
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,d0x1,d3x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.1,ay,hg,high.eq,d0x1,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·linarith only[ie,high.w2,d0x1,d5x0,d5x1]
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
      ·rcases step53 w (173) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.1,hg,high.eq,d0x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,high.eq,high.w5,d0x2,d2x0,d3x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,d2x0,d5x0,d6x0]
        ·rcases step53 w (174) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.1,hg,high.eq,d0x1,d4x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x2,d2x0,d6x0,d7x0,d8x0]
         ·rcases step53 k (86) with d8x0|d8x0
          ·rcases step53 r (89) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,d2x0,d7x0,d8x0,d10x0,d11x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d8x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d8x0,d10x0,d12x0]
          ·rcases step53 r (89) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,hg,ie,hw,high.eq,d0x1,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x2,d2x0,d10x0,d11x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d3x0]
     ·rcases step53 k (255) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d0x1,d2x0,d3x0,d4x0]
      ·rcases step53 r (257) with d5x0|d5x0
       ·rcases step53 w (513) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ya,ie,high.eq,d0x1,d2x0,d2x1,d3x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
        ·linarith only[h.q.he.2,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d2x0,d2x1,d6x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,ie,lm,high.eq,d0x1,d2x1]
theorem stableE128_1_63:EvenRules53 128 ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,yn,ay,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d3x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,d0x0,d2x0,d3x0,d4x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,kz,d2x0,d2x5,ve,vr,vw]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,d0x0,d2x0,d3x0,d4x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,kz,d2x0,d2x5,ve,vr,vw]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,d0x0,d2x0,d3x0,d4x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,kz,d2x0,d2x5,ve,vr,vw]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,d0x0,d2x0,d3x0,d4x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,kz,d2x0,d2x5,ve,vr,vw]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,az,d0x0,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,d0x0,d2x0,d3x0,d4x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,kz,d2x0,d2x5,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,ut,yn,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ue,yn,hg,hw,d1x0]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d0x0,d3x0,d3x3,d3x5,d4x0]
      ·linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,hg,ie,d3x0,d4x0,d5x0,d5x3,d5x5]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,d5x0]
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
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,cm,hg,lm,high.w2,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,av,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,yn,hg,la,high.eq,d0x0,d5x0]
       ·linarith only[high.eq,d1x0,d2x0,d3x1,d4x0,d5x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,high.eq,d0x0,d2x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0,d6x0]
       ·rcases step53 w (171) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d2x0,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,d0x0,d5x0,d6x0,d7x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,high.eq,d2x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d2x0,d3x1,d3x2,d6x0,d7x0]
     ·rcases step53 a (2) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d3x2,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0,d6x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,hg,high.eq,d3x2,d5x0]
       ·rcases step53 p (373) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d0x0,d3x1,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0,d7x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d0x0,d3x1,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.1,ay,high.eq,d1x0,d2x0,d3x1,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,hg,ie,hw,high.eq,d3x1,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases step53 k (106) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,lm,high.eq,d0x0,d2x0,d3x1,d4x0,d6x0,d7x0]
        ·rcases step53 k (106) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d6x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.1,ay,high.eq,d1x0,d2x0,d3x1,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,hg,ie,hw,high.eq,d3x1,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases step53 k (106) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,lm,high.eq,d0x0,d2x0,d3x1,d4x0,d6x0,d7x0]
        ·rcases step53 k (106) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d6x0,d7x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·linarith only[h.q.he.2,hg,high.eq,d0x1,d0x3,d1x0,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,ie,high.eq,d0x0,d0x1,d0x5,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,d0x0,d0x1,d0x5,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
theorem stableE128_2_63:EvenRules53 128 ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,yn,ay,ez,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ay,az,d0x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ay,az,d0x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ay,az,d0x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ay,az,d0x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ay,az,d0x0,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 b (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.so,un,ut,yn,hg,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.so,un,ut,ue,yn,hg,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,re,un,ut,yn,hg,d3x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,hw,d2x0,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,yn,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hg,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d1x0,d4x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hg,d1x0,d1x2,d1x5,d2x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,d1x0,d2x0,d3x0,d3x3,d3x5]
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
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,cm,hg,high.w2,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,hg,la,high.eq,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 r (256) with d3x0|d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,av,yn,ie,lm,la,high.eq,d2x0,d2x1,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d5x0]
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ie,lm,la,high.w2,d2x0,d2x1,d3x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d2x0,d4x1,d5x0]
       ·linarith only[h.q.hi,d0x0,d3x0,d4x1,d5x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d4x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,un,ut,ay,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·rcases step53 k (256) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,lm,high.eq,d2x0,d2x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,un,ut,ay,high.eq,high.w5,d0x0,d2x0,d2x1,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
