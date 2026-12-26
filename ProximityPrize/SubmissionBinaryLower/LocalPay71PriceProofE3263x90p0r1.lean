import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false


section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE3263x90p0r1:EvenRules53 32 ⟨20000003000,9593024179,-10844062929,5504357498,4902621724,-10406978821,-6251455410,674416943,2095931998,12569770470,203489416,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ez,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,ezr,d0x0,d2x0]
    ·rcases step53 r (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,d0x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d5x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,d0x0,d2x0,d3x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x3,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,ay,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,yn,hg,hw]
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
    ·linarith only[h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,ie,la,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·linarith only[d2x0,d3x0,d4x0]
      ·rcases step53 k (19) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.b0,h.so,ie,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,cm,hg,la,high.eq,d0x0,d4x0,d5x0,d6x0]
       ·linarith only[h.b0,h.bi,h.so,h.pay.pos,un,ay,cm,hg,ie,high.eq,d0x0,d1x0,d4x0,d5x0]
     ·rcases step53 r (27) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,um,ay,cm,hg,ie,high.eq,d0x0,d2x0,d3x2,d4x0]
      ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ay,cm,hg,high.eq,d0x0,d2x0,d4x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,un,ut,yn,hg,la,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,la,hw,high.eq,d0x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 w (39) with d5x0|d5x0
       ·rcases step53 k (19) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,high.eq,d2x1,d3x0,d4x0,d5x0,d6x0]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·linarith only[h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,cm,hg,d0x0,d1x0,d3x0,d4x0,d6x0,d7x0]
         ·linarith only[d2x1,d7x1]
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,d0x0,d3x0,d4x0,d5x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hw,high.eq,d0x0,d2x1,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hw,high.eq,d0x0,d2x1,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hw,high.eq,d0x0,d2x1,d6x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,hg,high.eq,d0x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x1]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,yn,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1]
      ·rcases step53 p (53) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d4x1,d4x3,d5x0]
       ·rcases step53 e (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,yn,high.eq,d0x0,d1x0,d2x0,d4x1,d4x3,d6x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,d0x0,d1x0,d4x2,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d4x3]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x1,d4x2]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d6x0|d6x0
        ·rcases step53 k (27) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d5x0,d8x0]
          ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3,d4x1,d5x0,d7x0,d8x0]
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d2x0,d3x3,d4x1,d5x0,d6x0,d7x0]
        ·rcases step53 k (27) with d7x0|d7x0
         ·linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d1x0,d2x0,d4x1,d5x0,d6x0,d7x0]
       ·linarith only[h.q.he.2,h.bi,d2x0,d4x1,d5x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d4x3]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1,d2x5]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x120p0r0:EvenRules53 64 ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d1x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d1x2,d2x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.pay.floor,un,uv,av,rb,hg,ie,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,d0x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d2x0,d3x0,d3x3]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hw,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hw,d3x0]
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
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d4x0]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.pay.floor,un,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d6x1]
       ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0,d5x1,d5x2,d5x3]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.pay.pole.1,un,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x1,d5x3]
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d5x1]
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d5x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d0x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d2x0,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·rcases step53 k (37) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d4x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d5x0,d6x0]
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,d1x0,d3x0,d4x0,d5x0,d6x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,d3x0,d5x0,d6x0]
        ·rcases step53 k (38) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,hg,ie,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,un,hg,d1x0,d3x0,d6x0,d7x0]
       ·rcases step53 k (38) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d5x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[ay,d5x1,d6x0]
        ·rcases step53 r (52) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,d3x0,d4x0,d5x1,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (26) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d3x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,d1x0,d3x0,d8x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,d3x0,d5x2]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.floor,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d5x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hi,high.eq,d0x0,d1x0,d2x0,d4x1,d4x2,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d5x2,d5x3]
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 a (18) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (25) with d9x0|d9x0
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d5x3,d6x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x3,d11x0,d12x0]
             ·rcases step53 r (50) with d12x0|d12x0
              ·linarith only[ya,hg,high.eq,high.w5,d1x0,d4x1,d6x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d5x3,d10x0,d12x0]
            ·linarith only[h.q.hc,h.b0,h.pay.pole.1,un,high.eq,high.w5,d1x0,d2x0,d3x0,d5x3,d6x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x0,d4x1,d5x3,d8x0,d9x0]
          ·rcases step53 w (93) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.pay.pole.1,un,ya,hg,high.eq,d1x0,d3x0,d5x3,d8x0,d9x0]
           ·linarith only[high.eq,high.w5,d1x0,d2x0,d4x1,d6x0,d7x0,d9x0]
         ·rcases step53 p (52) with d8x0|d8x0
          ·linarith only[h.pay.floor,high.eq,high.w5,d1x0,d2x0,d3x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hi,d1x0,d4x1,d9x0]
           ·linarith only[h.q.hc,h.b0,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d1x0,d2x0,d3x0,d6x0,d7x0,d9x0]
        ·linarith only[h.q.he.2,d1x0,d4x1,d6x0]
      ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.pole.1,un,ie,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x3]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,d1x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,d2x1]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases step53 w (76) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·linarith only[hg,hw,high.eq,d1x1,d1x3,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,hg,ie,high.eq,d1x0,d1x1,d4x0,d5x0]
      ·linarith only[high.eq,d1x1,d1x3,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d1x1,d2x0,d3x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,high.eq,high.w2,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,high.eq,high.w2,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,high.eq,high.w2,d1x0,d1x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x177y0r3:EvenRules53 256 ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,erz,kz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw]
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
  ·rcases splitGap53 h.q.hp (by decide) (102) with d1x0|d1x0
   ·rcases step53 r (204) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d2x0]
    ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,cm,hg,la,high.eq,d0x0,d1x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d1x0,d2x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,d0x0,d1x0,d2x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d2x1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ay,ie,high.eq,high.w2,d0x0,d1x0,d2x1,d2x3]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x1,d4x2,d4x3]
      ·rcases splitGap53 h.q.hp (by decide) (104) with d5x0|d5x0
       ·rcases step53 a (68) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (103) with d8x0|d8x0
          ·rcases step53 k (220) with d9x0|d9x0
           ·rcases step53 a (61) with d10x0|d10x0
            ·rcases step53 r (204) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (101) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d14x0|d14x0
                ·rcases step53 k (219) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (99) with d16x0|d16x0
                  ·rcases step53 a (50) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (98) with d19x0|d19x0
                     ·rcases step53 k (218) with d20x0|d20x0
                      ·rcases step53 a (43) with d21x0|d21x0
                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d21x0]
                       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d20x0,d21x0]
                      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d19x0,d20x0]
                     ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d15x0,d18x0,d19x0]
                    ·rcases step53 r (198) with d19x0|d19x0
                     ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d18x0,d19x0]
                     ·linarith only[high.eq,d0x0,d1x0,d15x0,d17x0,d19x0]
                   ·rcases step53 k (218) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d17x0,d18x0]
                    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d16x0,d17x0,d18x0]
                  ·rcases step53 p (418) with d17x0|d17x0
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·linarith only[high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x3,d15x0,d17x0,d19x0]
                     ·linarith only[h.q.he.2,d2x1,d3x0,d19x0]
                    ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d18x0]
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d15x0,d16x0,d17x0,d18x0]
                    ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d18x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d14x0,d15x0]
                ·rcases step53 k (219) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,d1x0,d3x0,d4x3,d13x0,d14x0,d15x0]
               ·linarith only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d9x0,d12x0,d13x0]
              ·rcases step53 p (391) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d12x0,d14x0]
                ·linarith only[h.q.hi,d2x1,d3x0,d11x0,d14x0]
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d12x0,d14x0]
                ·linarith only[h.q.hi,d2x1,d3x0,d11x0,d14x0]
             ·linarith only[high.eq,d0x0,d1x0,d9x0,d10x0,d11x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with d11x0|d11x0
             ·linarith only[ay,d10x0,d11x0]
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,d2x1,d3x0,d12x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[high.eq,high.w5,d0x0,d1x0,d9x0,d10x0,d12x0,d14x0]
                ·linarith only[h.q.he.2,d2x1,d3x0,d14x0]
               ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d13x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d3x0,d4x3,d8x0,d9x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d7x0,d8x0]
         ·rcases step53 r (208) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d4x3,d5x0,d6x0,d7x0,d8x0]
        ·rcases step53 k (220) with d7x0|d7x0
         ·linarith only[h.q.he.2,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d6x0,d7x0]
         ·rcases step53 p (324) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,hg,high.eq,high.w5,d3x0,d5x0,d6x0,d7x0,d8x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x3,d5x0,d6x0]
        ·rcases step53 p (314) with d7x0|d7x0
         ·rcases step53 w (373) with d8x0|d8x0
          ·linarith only[h.q.he.2,hg,high.eq,d0x0,d2x1,d3x0,d4x3,d5x0,d7x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (105) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d6x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,h.bi,d2x1,d3x0,d10x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d9x0]
         ·rcases step53 w (373) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x1,d3x0,d4x3,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (105) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x1,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d9x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x3]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x233p0r15 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ezr,erz,az,d0x0,d1x0]
   ·rcases step53 e (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,erz,kz,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ay,erz,d0x0,d1x1,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,az,d0x0,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,d0x0,d1x1,d1x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hmin,ez,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,yn,hmin,hg,d1x0,d2x0,d3x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uk,yn,hmin,hg,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,hg,d2x0,d2x2,d2x5,d3x0,d4x0]
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,hg,ie,d0x0,d1x0,d2x0,d2x5,d4x0]
   ·rcases step53 i (0) with d2x0|d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d2x0,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,hmin,hg,d0x0,d1x0,d2x0,d4x0,d4x5]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,uk,yn,hmin,hg,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d0x0,d2x0,d3x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hmin,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hrp (by decide) (-206) with d2x0|d2x0
    ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0,d3x0]
     ·rcases splitMultiple53 htri (by decide) (411) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d3x0,d4x0]
      ·rcases splitMultiple53 hgap (by decide) (207) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (129) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,high.eq,d1x0,d4x0,d5x0,d6x0]
        ·rcases splitMultiple53 hgre (by decide) (-414) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (312) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,un,ut,yn,hg,ie,la,high.eq,d1x0,d6x0,d8x0]
          ·rcases splitMultiple53 hgap (by decide) (209) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d8x0,d9x0]
           ·rcases splitMultiple53 h.hd (by decide) (130) with d10x0|d10x0
            ·linarith only[h.q.he.2,d1x0,d8x0,d9x0,d10x0]
            ·rcases splitMultiple53 hgap (by decide) (210) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d10x0,d11x0]
             ·rcases splitMultiple53 hkpe (by decide) (315) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d11x0,d12x0]
              ·rcases splitMultiple53 hgap (by decide) (211) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,la,high.eq,d1x0,d13x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d6x0,d7x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,hg,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,ay,hmin,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,hmin,high.eq,high.w2,d1x0,d2x0,d3x2,d3x3]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,hmin,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2,d4x3]
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,h.pay.floor,ut,ay,hmin,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3,d5x0,d6x0]
        ·linarith only[h.q.he.2,d0x0,d3x1,d6x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d5x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hmin,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,hmin,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[d0x4,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0,d3x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d3x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d3x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ay,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x253p0r0:EvenRules53 64 ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ut,yn,ezr,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,um,ut,ay,rb,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,ut,uv,yn,kz,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pole.1,h.pay.floor,ut,av,yn,rb,hg,ie,hw,d0x0]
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
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·linarith only[d0x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 w (85) with d5x0|d5x0
       ·rcases step53 k (43) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d4x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.w5,d5x0,d6x0,d7x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hi,h.q.ha,un,av,yn,cm,hg,high.eq,d2x0,d3x1,d4x0,d5x0,d7x0]
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,un,yn,ie,lm,high.eq,d2x0,d3x1,d4x0,d5x0,d6x0,d7x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d6x0]
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,un,av,yn,ya,hg,ie,high.eq,d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,un,ay,ie,lm,high.eq,high.w5,d2x0,d3x1,d5x0,d6x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,ie,lm,high.eq,high.w2,d2x0,d3x1,d5x0,d5x1]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,ie,lm,high.eq,high.w2,d2x0,d3x1,d5x0,d5x1]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,cm,ie,lm,high.eq,high.w2,d2x0,d3x1,d5x1]
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.1,h.b0,h.so,h.pay.pos,um,uv,ay,cm,hg,ie,high.eq,d0x0,d1x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,uv,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x1]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,ie,lm,high.eq,d0x0,d0x1,d1x2,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,ie,lm,high.eq,d0x0,d0x1,d1x2,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,cm,ie,lm,high.eq,d0x0,d0x1,d1x2,d3x1]
  ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
   ·rcases step53 r (42) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,yn,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0,d5x0]
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d4x0,d4x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d1x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d1x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,high.eq,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,ut,yn,ie,high.eq,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,yn,ie,high.eq,d0x3,d1x0,d2x0,d3x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[ay,d3x1,d4x0]
      ·rcases step53 k (44) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,d3x1,d4x0,d6x0]
        ·linarith only[high.eq,d0x1,d1x0,d2x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 a (2) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,hg,high.eq,d3x1,d5x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ie,high.eq,d1x0,d2x0,d3x3,d4x0,d7x0,d8x0]
         ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
          ·rcases step53 r (44) with d9x0|d9x0
           ·linarith only[hg,high.eq,d0x1,d1x0,d7x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.he.2,hg,high.eq,d5x0,d6x0,d7x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,d2x0,d3x3,d6x0,d9x0,d10x0,d11x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.he.2,hg,high.eq,d5x0,d6x0,d7x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,high.eq,d0x1,d2x0,d3x3,d6x0,d9x0,d10x0,d11x0]
          ·linarith only[d7x0,d8x1]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,hg,ie,high.eq,d3x1,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,high.eq,d0x1,d2x0,d3x3,d6x0,d7x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,d3x2,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d3x3,d4x0,d5x0]
      ·linarith only[d3x1,d4x1]
    ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,d0x1,d0x3,d2x0,d2x1]
    ·rcases step53 k (129) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (8) with d4x0|d4x0
      ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,d0x1,d2x0,d2x1,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,high.w5,d0x1,d2x0,d3x0,d4x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,yn,ay,ie,high.eq,d0x3,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,ie,high.eq,high.w2,d0x1,d0x3,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,cm,hg,high.eq,d0x1,d0x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,yn,lm,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d3x0,d4x1,d4x2,d4x3]
      ·rcases step53 i (0) with d5x0|d5x0
       ·rcases step53 a (18) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (25) with d8x0|d8x0
          ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x1,d1x0,d2x0,d3x0,d4x3,d5x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,d0x1,d1x0,d2x0,d3x0,d4x3,d7x0,d8x0]
         ·rcases step53 w (93) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ya,hg,high.eq,d1x0,d2x0,d4x3,d5x0,d7x0,d8x0]
          ·linarith only[high.eq,high.w5,d0x1,d1x0,d3x0,d5x0,d6x0,d8x0]
        ·rcases step53 p (52) with d7x0|d7x0
         ·linarith only[h.pay.floor,high.eq,high.w5,d0x1,d1x0,d2x0,d3x0,d5x0,d6x0,d7x0]
         ·rcases step53 k (55) with d8x0|d8x0
          ·linarith only[high.eq,high.w5,d0x1,d1x0,d2x0,d3x0,d5x0,d6x0,d8x0]
          ·rcases step53 a (19) with d9x0|d9x0
           ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d1x0,d3x0,d4x3,d5x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,d0x1,d1x0,d3x0,d5x0,d8x0,d9x0]
       ·linarith only[h.q.he.2,d0x1,d1x0,d5x0]
     ·linarith only[h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,ut,yn,lm,high.eq,d0x1,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,ut,yn,lm,high.eq,d0x1,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hi,h.pay.pos,h.pay.pole.1,ut,yn,ya,cm,lm,high.eq,d0x1,d0x3,d1x0,d3x1]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases step53 k (43) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,lm,high.w5,d1x0,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.he.1,ay,hg,high.eq,d0x1,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x3,d3x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[hg,high.eq,d0x1,d2x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x3,d3x0,d5x0,d6x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,d0x1,d0x3,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d3x0,d5x0,d6x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,d0x3,d1x0,d3x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
   ·rcases step53 k (43) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,lm,high.w5,d1x0,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.he.1,ay,hg,high.eq,d0x1,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x3,d3x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d4x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[hg,high.eq,d0x1,d2x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x3,d3x0,d5x0,d6x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,d0x1,d0x3,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d3x0,d5x0,d6x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x3,d1x0,d3x0,d3x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,d0x3,d1x0,d3x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
