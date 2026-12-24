import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointE32_0_63:EvenRules53 32 ⟨19387437,16463268,-15455080,6501898,6272014,-3686672,-7641014,0,2508716,8477160,232407,1346185,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,hw,high.eq,d2x0]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases step53 k (19) with d2x0|d2x0
    ·rcases step53 e (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.b0,h.so,ie,d1x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (12) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,la,high.eq,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,d0x0,d2x0,d3x0,d4x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,high.eq,d0x0,d1x0,d3x0,d3x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d0x0,d1x0,d3x1,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,lm,high.eq,d1x0,d2x0,d3x1,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
      ·rcases step53 T (10) with d5x0|d5x0
       ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pos,ya,ie,lm,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d6x0,d7x0]
         ·rcases step53 k (26) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d6x0,d8x0]
        ·linarith only[un,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,un,ya,lm,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
         ·linarith only[um,d5x0,d7x0]
         ·rcases step53 p (4) with d8x0|d8x0
          ·rcases step53 a (5) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d3x1,d6x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·linarith only[ay,d9x0,d10x0]
            ·rcases step53 r (24) with d11x0|d11x0
             ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d11x0,d12x0]
              ·rcases step53 k (27) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ie,high.w5,d0x0,d1x0,d7x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d13x0]
          ·rcases step53 k (26) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (12) with d10x0|d10x0
            ·rcases step53 p (6) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d6x0,d7x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.bi,un,hg,high.eq,high.w5,d0x0,d2x0,d7x0,d8x0,d9x0,d10x0,d12x0]
             ·rcases step53 w (45) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d2x0,d6x0,d7x0,d9x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.bi,un,ie,high.w5,d1x0,d2x0,d7x0,d9x0,d10x0,d11x0,d12x0]
            ·rcases step53 p (5) with d11x0|d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ie,high.w5,d0x0,d1x0,d7x0,d8x0,d10x0,d12x0]
              ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d11x0,d12x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ie,high.w5,d0x0,d1x0,d7x0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,high.w5,d1x0,d2x0,d7x0,d11x0,d12x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d3x1,d3x3]
     ·rcases step53 k (27) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d5x0|d5x0
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 a (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d6x0,d9x0]
           ·rcases step53 p (49) with d10x0|d10x0
            ·linarith only[h.q.he.2,lm,high.w5,d0x0,d1x0,d2x0,d3x3,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.pay.pole.1,un,lm,high.w5,d0x0,d1x0,d2x0,d6x0,d7x0,d8x0,d9x0,d10x0]
          ·linarith only[high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d7x0,d8x0]
         ·linarith only[h.q.he.2,d2x0,d3x1,d7x0]
        ·linarith only[h.q.he.2,h.bi,d2x0,d3x1,d6x0]
       ·rcases step53 r (25) with d6x0|d6x0
        ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d3x1,d5x0,d6x0]
        ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d4x0,d6x0]
      ·rcases step53 a (13) with d5x0|d5x0
       ·rcases step53 r (28) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (13) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·linarith only[h.q.hi,d2x0,d3x1,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d3x3,d4x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d9x0,d10x0,d11x0]
           ·rcases step53 p (7) with d10x0|d10x0
            ·rcases step53 w (47) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,d2x0,d4x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d8x0,d11x0]
            ·rcases step53 w (47) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,d2x0,d4x0,d8x0,d9x0,d11x0]
             ·linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x1,d8x0,d11x0]
          ·linarith only[h.q.hi,d2x0,d3x1,d6x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (13) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x0,d3x1,d7x0,d8x0]
          ·linarith only[h.q.hi,d2x0,d3x1,d6x0,d8x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d6x0|d6x0
        ·linarith only[ay,d5x0,d6x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d2x0,d3x1,d7x0]
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 p (11) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,d0x0,d1x0,d5x0,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d7x0,d8x0,d10x0]
           ·linarith only[h.q.he.2,d2x0,d3x1,d9x0]
          ·linarith only[h.q.he.2,h.bi,d2x0,d3x1,d8x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lm,high.eq,high.w2,d1x1]
theorem pointE32_1_63:EvenRules53 32 ⟨41025628,27133404,-25351288,11971899,9040154,-17053345,-12381862,681502,3752272,17435222,238121,7215172,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,az,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,yn,cm,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d1x0,d2x1,d2x3]
    ·linarith only[h.q.he.2,h.q.ha,hg,lm,high.eq,high.w2,d0x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,uv,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·rcases step53 k (22) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,av,ay,hg,high.eq,d2x0,d3x0,d7x0]
         ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d4x0,d5x0,d6x0,d7x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,ya,hg,high.eq,d2x0,d3x0,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d5x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (12) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d4x0,d7x0]
        ·rcases step53 k (23) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d5x0,d8x0,d9x0]
           ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d6x0,d7x0,d8x0,d9x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d5x0,d9x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d7x0,d9x0]
         ·rcases step53 r (27) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (13) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hv.1,av,hg,high.eq,d2x0,d3x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d6x0,d10x0]
           ·linarith only[h.q.he.1,d8x0,d9x0]
          ·rcases step53 w (48) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d7x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d8x0,d10x0,d11x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d7x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,d1x0,d2x0,d2x1,d3x0,d8x0,d9x0,d10x0,d11x0]
           ·rcases step53 e (0) with d10x0|d10x0
            ·rcases step53 k (24) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.b0,h.so,ie,d9x0,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d12x0|d12x0
              ·rcases step53 r (29) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (14) with d14x0|d14x0
                ·linarith only[h.q.hv.1,ie,high.w5,d1x0,d9x0,d10x0,d14x0]
                ·linarith only[h.q.he.1,d13x0,d14x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d11x0,d12x0,d13x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d11x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ya,ie,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d12x0,d13x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d12x0|d12x0
              ·linarith only[h.q.hc,uv,ay,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d7x0,d9x0,d10x0,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hv.1,h.so,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d7x0,d9x0,d10x0,d11x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,uv,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d9x0,d10x0,d11x0,d12x0,d13x0]
             ·rcases step53 r (29) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[d7x0,d9x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,uv,ay,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d8x0,d10x0,d13x0]
              ·rcases splitGap53 h.q.hp (by decide) (14) with d13x0|d13x0
               ·linarith only[h.q.he.2,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,ay,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d10x0,d11x0,d13x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,un,yn,hg,high.eq,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,un,uv,ay,ie,high.eq,high.w2,high.w5,d1x0,d2x1,d3x0,d4x0]
    ·rcases step53 k (21) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 w (38) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,la,hw,high.eq,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,high.eq,d5x0,d6x0]
       ·rcases step53 k (19) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.b0,h.so,ie,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (12) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,d4x0,d5x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d5x0,d6x0,d7x0,d8x0]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d4x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,d4x0,d6x0,d7x0,d8x0]
         ·linarith only[high.eq,d1x0,d4x0,d5x0,d7x1,d7x3]
      ·linarith only[high.eq,d0x0,d1x0,d2x1,d3x0,d4x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d2x3,d4x0,d5x0,d6x0]
       ·rcases step53 w (43) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,hg,high.eq,d3x0,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d2x3,d4x0,d5x0,d6x0,d7x0,d8x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d3x0,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x3,d4x0,d5x0,d6x0,d7x0,d8x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d3x0,d4x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x1,d2x2,d2x3,d4x0,d6x0,d7x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ie,high.eq,d1x0,d3x0,d4x0,d4x1,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d2x3,d4x0,d4x1,d5x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 a (2) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d2x2,d3x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0,d5x0,d6x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,ay,hg,high.eq,d2x2,d5x0]
       ·rcases step53 k (27) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d7x0|d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (11) with d9x0|d9x0
           ·rcases step53 p (49) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d1x0,d2x3,d3x0,d5x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,lm,high.w5,d1x0,d3x0,d4x0,d5x0,d8x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d2x3,d3x0,d5x0,d6x0,d8x0,d9x0]
          ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d8x0]
         ·rcases step53 r (25) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d7x0,d8x0]
          ·linarith only[h.q.he.2,high.w5,d1x0,d2x1,d3x0,d5x0,d6x0,d8x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d1x0,d2x1,d2x3,d3x0,d6x0]
     ·linarith only[h.q.hi,high.eq,high.w2,d0x0,d1x0,d2x2,d3x0,d3x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.1,ay,high.eq,d0x0,d1x0,d2x1,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,hg,ie,high.eq,d2x1,d2x3,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d1x0,d2x2,d2x3,d4x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.1,ay,high.eq,d0x0,d1x0,d2x1,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,hg,ie,high.eq,d2x1,d2x3,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d1x0,d2x2,d2x3,d4x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
