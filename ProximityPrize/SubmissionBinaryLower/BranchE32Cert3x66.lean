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
theorem planE32volume1x66:EvenRules53 32 ⟨306479754,143225348,-153283468,79442556,47578645,-121498519,-74096373,11878518,21172144,137540900,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,yn,ay,ez,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d3x0]
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,erz,d0x0,d3x0]
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,erz,d0x0,d3x0]
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,erz,d0x0,d3x0]
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,erz,d0x0,d3x0]
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,erz,d0x0,d3x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.b0,h.bi,h.so,un,ut,yn,hg,hw]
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
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,cm,hg,ie,la,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ay,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,yn,hg,la,high.eq,d0x0,d5x0]
       ·linarith only[high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[ay,d3x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (13) with d5x0|d5x0
       ·rcases step53 k (19) with d6x0|d6x0
        ·rcases step53 r (26) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,d0x0,d3x1,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,high.eq,d2x0,d4x0,d5x0,d6x0,d7x0]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d4x0,d5x0,d6x0,d7x0]
         ·linarith only[d3x1,d7x1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,high.eq,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d6x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,hg,high.eq,d0x0,d3x2]
    ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,ie,la,hw,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d2x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d2x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d4x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d3x1,d5x0]
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d6x0]
        ·rcases step53 w (43) with d7x0|d7x0
         ·linarith only[h.q.he.1,hg,high.eq,d3x1,d4x1,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x2,d5x0,d6x0,d7x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d3x1,d5x0]
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d6x0]
        ·rcases step53 w (43) with d7x0|d7x0
         ·linarith only[h.q.he.1,hg,high.eq,d3x1,d4x1,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x2,d5x0,d6x0,d7x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases step53 a (3) with d5x0|d5x0
       ·rcases step53 p (58) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d2x0,d4x1,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·linarith only[h.q.hi,d2x0,d4x1,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d3x1,d7x0]
         ·rcases step53 k (26) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
        ·linarith only[h.q.hi,ay,ie,high.eq,d1x0,d3x2,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d7x0]
         ·rcases step53 w (45) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,hg,d2x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (12) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d3x1,d7x0]
         ·rcases step53 k (26) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
        ·linarith only[h.q.hi,ay,ie,high.eq,d1x0,d3x2,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d7x0]
         ·rcases step53 w (45) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,hg,d2x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (12) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
