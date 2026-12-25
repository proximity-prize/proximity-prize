import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointE64_0_63:EvenRules53 64 ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,erz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,az,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d1x1,d1x2,d1x3,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d1x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ay,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,kwz,d0x0]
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
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,hg,d2x0,d3x0,d4x0]
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,d1x0,d3x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,re,ie,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,un,ut,yn,hg,d1x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,hw,d2x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,yn,hg,d2x0,d5x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,un,ut,yn,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,hg,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,un,ut,yn,hg,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·rcases step53 r (3) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.so,h.pay.pos,un,ut,yn,hg,hw,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,hg,hw,d4x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,un,ut,yn,hg,d1x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d0x0,d5x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,d0x0,d1x0,d4x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,av,yn,ay,rb,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,un,av,yn,hg,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,av,yn,ay,rb,hg,ie,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,d3x0,d4x0,d5x0,d5x3]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d5x0]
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
   ·rcases step53 r (50) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·rcases step53 w (77) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d1x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,hg,high.eq,d0x0,d3x0,d5x0]
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,la,high.eq,d5x0]
       ·linarith only[h.q.he.2,h.bi,h.pay.pos,un,ut,yn,cm,hg,d0x0,d2x0,d3x0,d4x0,d5x0]
     ·rcases step53 k (37) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·linarith only[h.q.he.2,d1x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,hg,high.eq,d1x0,d5x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x0]
     ·rcases step53 b (0) with d4x0|d4x0
      ·rcases step53 i (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·linarith only[lm,high.eq,high.w2,d1x0,d2x0,d3x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d2x0,d3x3,d4x0,d6x0,d7x0]
        ·rcases step53 p (147) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d3x3,d6x0,d7x0,d8x0]
          ·rcases step53 a (4) with d9x0|d9x0
           ·linarith only[high.eq,high.w5,d0x0,d1x0,d2x0,d3x3,d5x0,d6x0,d7x0,d9x0]
           ·rcases step53 r (45) with d10x0|d10x0
            ·linarith only[hg,high.eq,high.w5,d0x0,d3x1,d5x0,d9x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases step53 p (121) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d13x0|d13x0
               ·linarith only[ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3,d5x0,d11x0,d12x0,d13x0]
               ·rcases step53 k (54) with d14x0|d14x0
                ·linarith only[high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d3x3,d5x0,d12x0,d14x0]
                ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3,d4x0,d14x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x0,d11x0,d13x0]
               ·rcases step53 k (54) with d14x0|d14x0
                ·linarith only[ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d3x3,d4x0,d12x0,d14x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x0,d6x0,d8x0]
          ·rcases step53 k (53) with d9x0|d9x0
           ·linarith only[ya,lm,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d8x0,d9x0]
           ·rcases step53 a (4) with d10x0|d10x0
            ·rcases step53 p (154) with d11x0|d11x0
             ·linarith only[h.q.he.2,high.eq,d0x0,d2x0,d3x3,d5x0,d6x0,d9x0,d10x0,d11x0]
             ·rcases step53 r (44) with d12x0|d12x0
              ·linarith only[ya,hg,lm,d0x0,d3x1,d6x0,d8x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,high.eq,d0x0,d2x0,d4x0,d8x0,d9x0,d10x0,d11x0,d12x0]
            ·rcases step53 r (45) with d11x0|d11x0
             ·linarith only[hg,high.eq,high.w5,d0x0,d3x1,d5x0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (22) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d7x0,d12x0]
       ·linarith only[h.q.he.2,d0x0,d3x1,d5x0]
      ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 w (256) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
     ·rcases step53 k (128) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ay,ie,lm,high.eq,d2x0,d3x0,d5x0]
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.b0,h.so,d3x0,d4x0,d6x0]
        ·rcases step53 w (257) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,ay,high.eq,d2x0,d2x1,d3x0,d8x0]
          ·linarith only[h.q.he.2,h.bi,h.pay.pos,un,ut,ya,high.eq,d0x0,d2x0,d2x1,d5x0,d6x0,d7x0,d8x0]
         ·rcases step53 k (127) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,d7x0,d8x0]
          ·rcases step53 r (129) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d7x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (64) with d10x0|d10x0
            ·linarith only[h.q.he.2,d9x0,d10x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,ay,high.eq,d2x0,d2x1,d4x0,d10x0]
      ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ay,ie,lm,high.eq,d2x0,d3x0,d6x0]
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,lm,high.w5,d3x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.he.2,h.pay.pos,un,ut,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d5x0,d6x0,d7x0,d8x0]
         ·linarith only[h.q.he.2,h.bi,h.pay.pos,un,ut,lm,high.eq,d0x0,d2x0,d2x1,d4x0,d5x0,d6x0,d7x0]
       ·rcases step53 w (258) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d2x1,d4x0,d6x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d0x4,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.eq,d0x0,d0x1,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d0x1,d2x1]
theorem pointE64_1_63:EvenRules53 64 ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,erz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,d0x0,d1x1,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d0x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d0x0,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d1x1,d1x2,d1x3,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,d0x0,d1x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,yn,hg,ie,hw]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d1x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d3x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 k (52) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d3x0,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,av,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0,d6x0,d7x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x2,d4x3,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith only[lm,high.eq,d0x0,d1x0,d3x0,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d2x0,d4x3,d5x0,d6x0,d8x0]
         ·linarith only[h.q.he.2,d2x0,d4x1,d7x0]
        ·linarith only[h.q.he.2,h.bi,d2x0,d4x1,d6x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d5x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d4x1]
    ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d2x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,yn,hg,ie,la,high.eq,d4x0]
      ·rcases step53 i (0) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,un,ut,yn,hg,ie,d2x0,d3x0,d4x0,d5x0]
     ·rcases step53 k (38) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,hg,ie,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ay,high.eq,d1x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,d1x0,d3x0,d5x0,d5x1,d5x5]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
         ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,lm,high.eq,d1x0,d3x0,d4x1,d5x0,d6x0,d7x0,d8x0]
          ·rcases step53 p (53) with d9x0|d9x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·linarith only[h.q.hv.1,hg,ie,lm,d0x0,d8x2,d10x0]
            ·linarith only[h.q.he.1,um,ay,high.eq,d1x0,d2x0,d4x1,d5x0,d7x0,d9x0,d10x0]
           ·rcases step53 r (44) with d10x0|d10x0
            ·linarith only[h.q.hv.1,hg,ie,lm,d0x0,d8x2,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x0,d7x0,d10x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,lm,high.eq,d1x0,d3x0,d5x0,d6x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 r (44) with d7x0|d7x0
         ·linarith only[h.q.hv.1,ya,hg,ie,lm,d0x0,d5x0,d7x0]
         ·rcases step53 T (20) with d8x0|d8x0
          ·rcases step53 k (52) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.bi,un,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d5x0,d6x0,d7x0,d8x0,d9x0]
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·rcases splitGap53 h.modT (by decide) (5) with d10x0|d10x0
            ·linarith only[d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d3x0,d6x0,d7x0,d10x0]
           ·rcases splitGap53 h.modT (by decide) (4) with d10x0|d10x0
            ·linarith only[um,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.floor,ay,ie,high.eq,high.w5,d1x0,d2x0,d3x0,d6x0,d7x0,d9x0,d10x0]
        ·rcases step53 p (47) with d7x0|d7x0
         ·rcases step53 a (6) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,d1x0,d2x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 k (53) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d1x0,d3x0,d4x1,d7x0,d8x0,d9x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d6x0,d8x0]
          ·rcases step53 w (88) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,d1x0,d3x0,d4x1,d6x0,d8x0,d9x0]
           ·rcases step53 T (20) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d1x0,d3x0,d4x1,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,ay,high.eq,high.w5,d1x0,d3x0,d4x1,d8x0,d9x0,d10x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x0,d4x1,d7x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hi,d3x0,d4x1,d8x0]
          ·rcases step53 p (151) with d9x0|d9x0
           ·rcases step53 a (4) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.eq,d0x0,d1x0,d3x0,d4x1,d4x3,d7x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,hg,high.eq,high.w5,d3x0,d4x1,d6x0,d10x0]
           ·rcases step53 w (87) with d10x0|d10x0
            ·rcases step53 p (154) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,hg,high.eq,d3x0,d4x3,d5x0,d6x0,d7x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,hg,d0x0,d3x0,d5x0,d7x0,d8x0,d10x0,d11x0]
            ·linarith only[h.q.he.2,high.w5,d1x0,d3x0,d4x1,d6x0,d10x0]
        ·rcases step53 r (46) with d7x0|d7x0
         ·linarith only[h.q.hi,d3x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d4x3,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d8x0,d9x0,d11x0]
             ·linarith only[h.q.he.2,d3x0,d4x1,d11x0]
            ·linarith only[h.q.he.2,h.bi,d3x0,d4x1,d10x0]
           ·rcases step53 k (54) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.w5,d1x0,d2x0,d3x0,d4x1,d9x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (25) with d11x0|d11x0
             ·rcases step53 a (14) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d4x1,d4x3,d10x0,d13x0]
               ·rcases step53 r (50) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x0,d4x1,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,d1x0,d2x0,d3x0,d4x3,d11x0,d12x0,d13x0,d14x0]
              ·rcases step53 p (69) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d10x0,d11x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d10x0,d11x0,d12x0,d13x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d4x3,d11x0,d12x0]
              ·rcases step53 w (93) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,d2x0,d3x0,d4x1,d4x3,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d13x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d3x1,d3x5]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
