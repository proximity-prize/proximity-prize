import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableE64_0_63:EvenRules53 64 ⟨113790800,6885905,-101354266,47186337,35590650,-82776387,-47007739,7974662,10863401,71238824,0,150000500,251137,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,yn,ez,ezr,erz,d0x0,d1x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith only[d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,d0x0,d1x1,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d3x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,ez,erz,az,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,ez,erz,az,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,ez,erz,az,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,ez,erz,az,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,ez,erz,az,d0x0,d2x0,d3x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,yn,ez,kwz,d0x0]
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
      ·linarith only[h.q.hc,h.q.hi,h.so,re,un,ut,yn,hg,hw,d2x0,d3x0,d4x0]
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
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[d0x0,d1x0,d2x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,un,yn,cm,hg,ie,lm,la,high.eq,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d1x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ay,hg,high.eq,d0x0,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,uv,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ay,lm,high.eq,d0x0,d1x2,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ay,lm,high.eq,d0x0,d1x2,d3x0,d3x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ay,cm,lm,high.eq,d0x0,d1x2,d3x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 r (51) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,cm,hg,ie,la,high.eq,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·linarith only[h.q.he.2,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,d1x0,d3x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,yn,ie,la,hw,high.eq,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d1x0,d2x0,d4x0,d4x1,d4x5]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,la,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases step53 r (128) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ie,lm,la,high.w2,d2x0,d2x1,d3x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ie,la,high.eq,d2x0,d2x1,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w2,d2x0,d2x1,d4x0,d5x0,d6x0]
      ·rcases step53 k (127) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,high.eq,d2x0,d2x1,d4x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,ya,high.eq,d0x1,d0x2,d2x0,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[ya,d4x0,d6x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,la,high.eq,d0x1,d0x2,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x2,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,ut,yn,cm,hg,high.eq,d1x0,d2x0,d3x0,d4x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.he.2,lm,high.eq,d0x1,d1x0,d3x0,d4x0,d5x0]
       ·rcases step53 k (43) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x1,d0x2,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,high.w5,d0x1,d4x0,d5x0,d6x0,d7x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ay,d0x2,d3x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d4x0,d5x0,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (22) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.he.2,d3x0,d6x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.pay.pole.1,ut,ya,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d7x0,d8x0,d9x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,hg,high.eq,d0x2,d2x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x1,d1x0,d2x0,d4x0,d8x0,d9x0]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,d0x1,d1x0,d2x0,d4x1]
    ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,hw,high.eq,d0x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d1x0,d4x0]
      ·rcases step53 k (52) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d3x0,d4x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[ie,high.w2,d0x1,d6x0,d6x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,lm,high.eq,d1x0,d3x0,d3x1]
     ·rcases step53 w (257) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ya,ie,high.eq,d0x1,d1x0,d3x0,d3x1,d4x0]
      ·rcases step53 r (129) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d3x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
        ·linarith only[h.q.he.2,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d3x0,d3x1,d6x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,cm,lm,high.eq,d1x0,d3x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,hw,high.eq,d0x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d1x0,d4x0]
      ·rcases step53 k (52) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d3x0,d4x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[ie,high.w2,d0x1,d6x0,d6x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,lm,high.eq,d1x0,d3x0,d3x1]
     ·rcases step53 w (257) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ya,ie,high.eq,d0x1,d1x0,d3x0,d3x1,d4x0]
      ·rcases step53 r (129) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d3x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
        ·linarith only[h.q.he.2,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d3x0,d3x1,d6x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ya,cm,lm,high.eq,d1x0,d3x1]
theorem stableE64_1_63:EvenRules53 64 ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.oddLimit,un,yn,ezr,d0x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pole.1,ut,ay,ez,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ay,erz,d0x0,d1x1,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,erz,az,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,erz,az,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,erz,az,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,erz,az,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,erz,az,d3x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,erz,az,hz.hw,d0x0]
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
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.so,un,ut,ue,yn,hg,d2x0,d4x0,d5x0]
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
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,cm,hg,la,high.eq,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ay,high.eq,d1x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,yn,la,hw,high.eq,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,av,yn,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.ha,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.pay.pole.1,ut,yn,high.eq,d0x0,d2x0,d3x2,d4x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (20) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x0]
     ·rcases step53 k (53) with d4x0|d4x0
      ·linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·rcases step53 r (43) with d5x0|d5x0
       ·rcases step53 p (189) with d6x0|d6x0
        ·rcases step53 w (85) with d7x0|d7x0
         ·linarith only[h.q.he.2,hg,high.eq,d0x0,d3x2,d3x3,d4x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d5x0,d7x0]
        ·rcases step53 w (85) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,yn,hg,high.eq,d0x0,d4x0,d7x0]
         ·linarith only[h.q.he.2,lm,high.eq,d0x0,d2x0,d3x1,d5x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·linarith only[h.q.he.2,d5x0,d6x0]
        ·rcases step53 p (151) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d4x0,d8x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d4x0,d8x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d3x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d5x0]
       ·rcases step53 p (404) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d5x0,d7x0,d8x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d8x0,d9x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,ut,ie,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0,d10x0]
            ·rcases step53 k (52) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d9x0,d10x0,d11x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d2x0,d3x3,d6x0,d7x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d5x0,d7x0,d8x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d8x0,d9x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,ut,ie,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0,d10x0]
            ·rcases step53 k (52) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d9x0,d10x0,d11x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d2x0,d3x2,d5x0,d7x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d3x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d5x0]
       ·rcases step53 p (404) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d5x0,d7x0,d8x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d8x0,d9x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,ut,ie,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0,d10x0]
            ·rcases step53 k (52) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d9x0,d10x0,d11x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d2x0,d3x3,d6x0,d7x0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d5x0,d7x0,d8x0]
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,d5x0,d8x0,d9x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,ut,ie,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0,d9x0,d10x0]
            ·rcases step53 k (52) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d9x0,d10x0,d11x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d2x0,d3x2,d5x0,d7x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 w (256) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,av,ay,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,high.eq,d2x0,d2x1,d3x0,d4x1,d4x2]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 k (128) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.so,h.pay.pole.1,ut,ay,lm,high.eq,d2x0,d2x1,d3x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d5x0,d6x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d4x1,d5x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,lm,high.eq,d2x0,d2x1,d4x1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,ie,lm,high.eq,d2x0,d2x1,d4x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
