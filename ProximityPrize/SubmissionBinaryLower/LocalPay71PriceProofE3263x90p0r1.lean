import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

section ProofsLocalPay71PriceProofE3263x90p0r1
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
end ProofsLocalPay71PriceProofE3263x90p0r1

section ProofsLocalPay72PriceProofE3263x48tr7
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE3263x48tr7:EvenRules53 32 ⟨10294349236,10084998224,-13488416163,3762856702,3930443816,-6310365163,-4633308661,5698783,1573317203,10722549372,139567346,7341867796,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ezr,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,az,d0x0,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,d0x0,d1x0,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,un,yn,cm,hg,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d1x0,d2x2,d2x3]
    ·linarith only[h.q.he.2,h.q.ha,hg,lm,high.eq,high.w2,d0x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
      ·rcases step53 r (22) with d5x0|d5x0
       ·linarith only[h.q.hv.1,av,hg,ie,lm,d0x0,d2x0,d3x0,d5x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,d2x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,uv,ay,lm,high.eq,d1x0,d2x0,d2x1,d3x0,d4x0,d5x0,d6x0]
      ·rcases step53 k (22) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,hg,high.eq,d2x0,d3x0,d7x0]
         ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d4x0,d5x0,d6x0,d7x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,uv,ya,hg,high.eq,d2x0,d3x0,d6x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d5x0,d7x0]
       ·rcases splitGap53 h.q.hp (by decide) (12) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d4x0,d7x0]
        ·rcases step53 k (23) with d7x0|d7x0
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·linarith only[d2x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d5x0,d9x0,d10x0]
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d6x0,d7x0,d9x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d5x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d7x0,d10x0]
         ·rcases step53 r (27) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (13) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hv.1,av,hg,high.eq,d2x0,d3x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d6x0,d10x0]
           ·linarith only[h.q.he.1,d8x0,d9x0]
          ·rcases step53 w (48) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d7x0,d8x0,d10x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.so,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d7x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,d1x0,d2x0,d2x1,d3x0,d8x0,d9x0,d10x0,d11x0]
           ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
            ·linarith only[d2x0,d10x0]
            ·rcases step53 k (24) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,ay,ie,high.eq,high.w5,d1x0,d2x0,d3x0,d9x0,d10x1,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,uv,ay,high.eq,high.w5,d1x0,d2x0,d3x0,d10x1,d11x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,yn,hg,ie,la,high.eq,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,un,ay,ie,lm,high.eq,high.w2,high.w5,d1x0,d2x1,d3x0,d4x0]
    ·rcases step53 k (21) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 w (38) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,un,ut,yn,hg,ie,hw,high.eq,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,un,ut,av,yn,hg,ie,high.eq,d5x0,d6x0]
       ·rcases step53 e (0) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,yn,hg,la,high.eq,d4x0,d6x0]
      ·linarith only[h.q.hv.1,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0,d6x1]
        ·rcases step53 p (79) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d2x0,d5x0,d6x3,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d4x0,d5x0,d6x1,d7x0]
        ·linarith only[h.q.hi,high.eq,d0x0,d1x0,d2x0,d4x0,d6x1,d6x2]
        ·linarith only[h.q.he.1,high.eq,d0x0,d1x0,d2x0,d6x1]
        ·linarith only[h.q.he.1,high.eq,d0x0,d1x0,d2x0,d6x1]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ie,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,yn,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[ay,d2x1,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (13) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,high.eq,d2x1,d3x0,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ie,high.eq,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,d4x0,d5x0,d6x0]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[d2x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x1,d2x2,d2x3,d3x0,d4x0,d5x1,d6x0]
        ·linarith only[d2x1,d6x1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d1x0,d2x1,d2x2,d2x3,d3x0,d4x0,d5x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,d1x0,d2x1,d2x2,d3x0,d4x0,d5x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,d1x0,d2x1,d2x2,d3x0,d4x0,d5x3]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[ay,d2x1,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,hg,high.eq,d2x2,d5x0]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x1,d2x3,d3x0,d4x0,d5x0,d6x1,d6x2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d7x0|d7x0
         ·rcases step53 k (27) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (11) with d12x0|d12x0
              ·rcases step53 a (2) with d13x0|d13x0
               ·linarith only[h.q.hi,high.eq,d0x0,d1x0,d3x0,d5x0,d6x1,d8x0,d13x0]
               ·linarith only[h.q.hc,h.pay.pole.1,un,lm,high.w5,d1x0,d2x3,d3x0,d4x0,d5x0,d10x0,d11x0,d12x0,d13x0]
              ·linarith only[high.w5,d1x0,d3x0,d5x0,d6x1,d8x0,d11x0,d12x0]
             ·linarith only[h.q.he.2,d3x0,d6x1,d11x0]
            ·linarith only[h.q.he.2,h.bi,d3x0,d6x1,d10x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·linarith only[ya,high.eq,high.w5,d1x0,d3x0,d5x0,d6x1,d8x0,d9x0,d11x0]
             ·linarith only[h.q.he.2,d3x0,d6x1,d11x0]
            ·linarith only[h.q.he.2,h.bi,d3x0,d6x1,d10x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hi,d3x0,d6x1,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (12) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x3,d3x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x3,d3x0,d5x0,d7x0,d9x0,d10x0]
         ·rcases step53 k (27) with d8x0|d8x0
          ·linarith only[h.q.he.2,ya,high.eq,high.w5,d1x0,d3x0,d5x0,d6x1,d7x0,d8x0]
          ·rcases step53 e (0) with d9x0|d9x0
           ·linarith only[h.q.hi,d3x0,d6x1,d9x0]
           ·rcases step53 p (12) with d10x0|d10x0
            ·rcases step53 w (47) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,d3x0,d7x0,d8x0,d9x0,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·linarith only[h.q.he.2,ay,high.eq,high.w5,d1x0,d3x0,d6x1,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (13) with d13x0|d13x0
               ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x0,d6x1,d12x0,d13x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d14x0|d14x0
                ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,d1x0,d3x0,d5x0,d9x0,d10x0,d13x0,d14x0]
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,d1x0,d3x0,d5x0,d9x0,d14x0,d15x0,d16x0]
                  ·linarith only[h.q.he.2,d3x0,d6x1,d16x0]
                 ·linarith only[h.q.he.2,h.bi,d3x0,d6x1,d15x0]
            ·rcases step53 r (26) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x0,d6x1,d7x0,d11x0]
             ·rcases step53 w (47) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,d3x0,d7x0,d8x0,d9x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d13x0|d13x0
               ·linarith only[h.q.he.2,ay,high.eq,high.w5,d1x0,d3x0,d6x1,d12x0,d13x0]
               ·rcases splitGap53 h.q.hp (by decide) (13) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,d3x0,d6x1,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d3x0,d5x0,d9x0,d10x0,d14x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d1x0,d3x0,d5x0,d6x3]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d1x0,d3x0,d5x0,d6x3]
     ·linarith only[d2x1,d3x1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,la,high.eq,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,la,high.eq,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE3263x48tr7

section ProofsLocalWide71PriceProofE3263x105r0
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem wide71PriceProofE3263x105r0:EvenRules53 32 ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,uv,av,uk,ay,ez,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.pay.pos,re,un,yn,d0x0,d2x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ez,d0x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,ut,yn,d0x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,d0x0,d1x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d2x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,d0x0,d1x1,d3x0,d3x1,d3x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,rb,erz,az,hz.hw,d0x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·rcases step53 w (1) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases step53 k (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,hg,d2x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hs,re,ie,d1x0,d3x0,d4x0]
     ·rcases step53 b (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,re,ue,yn,hg,hw,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pos,re,un,ut,yn,hg,ie,d1x0,d2x0,d3x0,d4x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,hg,d2x0,d2x2,d2x5,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,hg,d0x0,d2x0,d2x5,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,d0x0,d2x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hg,hw,d0x0]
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
    ·rcases step53 r (21) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,un,yn,cm,hg,high.w2,d0x1,d2x0,d3x0,d4x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.he.2,d3x0,d6x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 k (21) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,hg,ie,la,high.eq,d2x0,d9x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d6x0,d8x0,d9x0]
          ·rcases step53 r (22) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.ha,hg,high.eq,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,d0x1,d2x0,d4x0,d5x0,d6x0,d9x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ay,high.eq,d0x1,d2x0,d4x0,d5x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,un,ay,high.eq,high.w5,d0x1,d2x0,d4x0,d5x0,d7x0,d9x0,d10x0]
         ·rcases step53 k (21) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (11) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d6x0,d8x0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ya,hg,high.eq,d2x0,d7x0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d8x0,d9x0,d10x0]
          ·rcases h.cash67 with d9x0|⟨d9x0,d9x1⟩
           ·linarith only[d0x0,d9x0]
           ·rcases step53 r (23) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[ya,hg,high.eq,d7x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,un,ya,ie,lm,high.w5,d2x0,d4x0,d5x0,d7x0,d9x1,d11x0]
            ·rcases splitGap53 h.q.hp (by decide) (11) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases step53 w (46) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ay,high.eq,d2x0,d4x0,d5x0,d8x0,d9x1,d13x0]
               ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d2x0,d4x0,d5x0,d9x1,d11x0,d12x0,d13x0]
              ·rcases step53 k (22) with d13x0|d13x0
               ·rcases step53 r (25) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,un,ay,ie,high.eq,d2x0,d4x0,d12x0,d13x0,d15x0]
               ·rcases step53 r (25) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d14x0,d15x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,un,ay,high.eq,d2x0,d4x0,d5x0,d9x1,d12x0,d13x0,d16x0]
                  ·linarith only[h.q.hc,h.q.hv.2,h.bi,un,ay,ie,high.eq,high.w5,d2x0,d4x0,d5x0,d9x1,d15x0,d16x0]
       ·linarith only[d0x0,d5x4]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,ie,lm,la,high.eq,d2x0,d4x0,d4x1]
      ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d4x0,d5x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,un,ay,ie,lm,high.eq,high.w2,d2x0,d4x0,d4x1,d5x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,cm,ie,lm,la,high.eq,d2x0,d4x1]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·linarith only[d0x0,d2x0]
    ·rcases step53 r (22) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,d1x2,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,hg,high.eq,d0x0,d1x0,d1x2,d2x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,uv,ay,high.eq,d0x0,d0x1,d1x0,d3x0,d4x0,d5x0,d6x0]
       ·rcases step53 k (21) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,d5x0,d7x0,d8x0]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d3x0,d4x0,d6x0,d8x0]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ya,hg,high.eq,d0x0,d1x0,d2x1,d5x0,d8x0]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d6x0,d7x0,d8x0]
        ·rcases step53 r (23) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·linarith only[hg,high.eq,d1x2,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,uv,ie,lm,high.eq,d0x0,d1x0,d2x1,d4x0,d5x0,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·rcases step53 w (46) with d9x0|d9x0
           ·rcases step53 r (24) with d10x0|d10x0
            ·rcases step53 k (22) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[ya,hg,high.eq,d5x0,d6x0,d10x0,d12x0]
              ·linarith only[d7x0,d9x0,d11x0,d12x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[hg,high.eq,d1x2,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.bi,uv,ay,ie,high.eq,high.w5,d0x0,d0x1,d1x0,d4x0,d8x0,d10x0,d12x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,uv,ay,high.eq,d0x0,d1x0,d2x1,d4x0,d6x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,uv,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d4x0,d9x0,d10x0,d11x0]
           ·rcases step53 k (22) with d10x0|d10x0
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,ay,ie,high.eq,d0x0,d1x0,d2x1,d4x0,d9x0,d10x0,d12x0]
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d4x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,uv,ay,high.eq,d0x0,d1x0,d2x1,d4x0,d9x0,d10x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,uv,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x1,d4x0,d12x0,d13x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,ie,lm,high.eq,d0x0,d1x0,d1x2,d2x1,d4x0,d4x1]
      ·rcases step53 w (129) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,high.eq,d0x0,d1x0,d1x2,d2x1,d4x0,d4x1,d5x0]
       ·rcases step53 p (3) with d6x0|d6x0
        ·rcases step53 r (65) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,d1x2,d5x0,d7x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,ie,high.eq,d1x0,d2x1,d4x0,d4x1,d5x0,d6x0,d7x0]
        ·rcases step53 r (65) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,d1x2,d5x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d4x0,d4x1,d7x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,cm,ie,lm,high.eq,d0x0,d1x0,d1x2,d2x1,d4x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (12) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,ut,yn,cm,hg,la,high.eq,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,hw,high.eq,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases step53 p (53) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,d0x2,d0x3,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,d0x2,d1x0,d2x0,d3x0]
    ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,high.eq,d0x1,d0x2,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (64) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ie,lm,la,high.w2,d2x0,d2x1,d3x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,high.eq,d2x0,d2x1,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,d2x0,d2x1,d4x0,d5x0,d6x0,d7x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,high.eq,high.w2,d2x0,d2x1,d5x0,d5x1,d5x5]
      ·rcases step53 k (63) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,high.eq,d2x0,d2x1,d4x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,high.eq,d0x1,d0x2,d2x0,d2x1,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[ya,d4x0,d6x1]
    ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,d0x1,d0x2,d2x1]
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·linarith only[h.q.hi,ay,high.eq,d0x1,d0x2,d1x0,d3x0,d4x0,d6x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0]
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,d0x2,d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,lm,high.eq,high.w5,d0x1,d0x3,d1x0,d2x0,d4x0,d6x0]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,d0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,d0x1,d1x0,d2x0,d4x1]
    ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (21) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,d0x1,d3x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
       ·rcases step53 r (22) with d6x0|d6x0
        ·linarith only[h.q.hv.1,hg,ie,lm,high.eq,d0x1,d1x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·linarith only[ay,high.eq,d0x1,d2x0,d3x0,d6x0,d7x0]
         ·linarith only[h.q.he.1,ay,high.eq,d0x1,d2x0,d3x0,d7x0]
      ·linarith only[ie,high.w2,d0x1,d4x0,d4x1]
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (23) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.1,hg,high.eq,d0x1,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.w5,d0x3,d2x0,d3x0,d5x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·linarith only[h.q.he.2,d6x0,d7x0]
         ·rcases step53 w (46) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.he.1,hg,high.eq,d0x1,d4x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d2x0,d5x0,d7x0,d8x0,d9x0]
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d8x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,d2x0,d8x0,d9x0,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d9x0,d13x0]
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d9x0,d11x0,d13x0]
           ·rcases step53 r (25) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d8x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,d0x1,d0x3,d12x0]
              ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d2x0,d5x0,d11x0,d12x0]
       ·linarith only[ya,d3x0,d5x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d3x0]
     ·rcases step53 k (63) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d0x1,d2x0,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 w (129) with d6x0|d6x0
        ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,high.eq,d0x1,d2x0,d2x1,d3x0,d5x0,d6x0]
        ·rcases step53 r (65) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (32) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d2x0,d2x1,d5x0,d8x0]
       ·linarith only[ie,high.w2,d0x1,d5x0,d5x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,ie,lm,high.eq,d0x1,d2x1]
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (21) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,d0x1,d3x0,d6x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
       ·rcases step53 r (22) with d6x0|d6x0
        ·linarith only[h.q.hv.1,hg,ie,lm,high.eq,d0x1,d1x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·linarith only[ay,high.eq,d0x1,d2x0,d3x0,d6x0,d7x0]
         ·linarith only[h.q.he.1,ay,high.eq,d0x1,d2x0,d3x0,d7x0]
      ·linarith only[ie,high.w2,d0x1,d4x0,d4x1]
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d4x0,d5x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (23) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·linarith only[h.q.he.1,hg,high.eq,d0x1,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.w5,d0x3,d2x0,d3x0,d5x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·linarith only[h.q.he.2,d6x0,d7x0]
         ·rcases step53 w (46) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·linarith only[h.q.he.1,hg,high.eq,d0x1,d4x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d2x0,d5x0,d7x0,d8x0,d9x0]
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d8x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,d2x0,d8x0,d9x0,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,d0x1,d9x0,d13x0]
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d9x0,d11x0,d13x0]
           ·rcases step53 r (25) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d2x0,d8x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,d0x1,d0x3,d12x0]
              ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x3,d2x0,d5x0,d11x0,d12x0]
       ·linarith only[ya,d3x0,d5x1]
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x1,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d3x0]
     ·rcases step53 k (63) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,d0x1,d2x0,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 w (129) with d6x0|d6x0
        ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,high.eq,d0x1,d2x0,d2x1,d3x0,d5x0,d6x0]
        ·rcases step53 r (65) with d7x0|d7x0
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (32) with d8x0|d8x0
          ·linarith only[h.q.he.2,d7x0,d8x0]
          ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d2x0,d2x1,d5x0,d8x0]
       ·linarith only[ie,high.w2,d0x1,d5x0,d5x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,ie,lm,high.eq,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalWide71PriceProofE3263x105r0
