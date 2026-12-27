import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x935h512:EvenRules53 512 ⟨25321343927,10386111458,-12548558846,5189775515,3840401881,-7776271685,-5165731875,349191324,1800000000020,10040791473,0,1800000000020,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,d0x0,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,d1x2,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,d1x2,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,d1x2,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,d1x2,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,d1x2,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,un,ut,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (170) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·linarith only[h.q.hv.1,h.q.ha,h.bi,un,ut,yn,cm,hg,lm,high.eq,high.w2,d0x0,d1x0]
  ·rcases h.highCash64 high.toHigh53 with ⟨d1x0,d1x1⟩|d1x0|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,un,ay,cm,hg,ie,lm,high.eq,d0x0,d1x0]
   ·rcases step53 k (341) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases step53 w (614) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,cm,hg,ie,la,hw,high.eq,d5x0]
       ·linarith only[h.q.hi,h.bi,un,ut,av,yn,cm,hg,ie,la,high.eq,d4x0,d5x0]
      ·rcases step53 e (0) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,un,ut,yn,cm,ie,high.eq,d1x0,d3x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (204) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,yn,cm,hg,la,high.eq,d3x0,d6x0]
        ·linarith only[h.q.hi,h.bi,un,ut,yn,cm,la,high.eq,d1x0,d3x0,d4x0,d5x0,d6x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,d2x0,d3x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,yn,cm,hg,high.eq,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,yn,cm,hg,high.eq,d0x0,d1x0,d3x0,d4x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,yn,cm,hg,ie,high.eq,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,yn,cm,hg,ie,high.eq,d0x0,d1x0,d3x0,d4x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·linarith only[ay,d1x1,d2x0]
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (205) with d4x0|d4x0
      ·rcases step53 k (307) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d1x1,d2x0,d3x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,high.eq,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[d1x1,d6x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,d3x0,d4x0,d5x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d1x0,d4x0]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,ie,high.eq,d1x1,d1x2,d2x0,d3x0,d4x1]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,ie,high.eq,d1x1,d1x2,d2x0,d3x0,d4x1]
      ·rcases step53 k (426) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,cm,ie,lm,high.eq,d1x1,d1x2,d2x0,d3x0,d5x0]
       ·rcases step53 w (683) with d6x0|d6x0
        ·linarith only[h.q.he.1,hg,high.eq,d1x1,d4x1,d6x0]
        ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,d1x2,d5x0,d6x0]
      ·rcases step53 k (426) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,cm,ie,lm,high.eq,d1x1,d1x2,d2x0,d3x0,d5x0]
       ·rcases step53 w (683) with d6x0|d6x0
        ·linarith only[h.q.he.1,hg,high.eq,d1x1,d4x1,d6x0]
        ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,d1x2,d5x0,d6x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·linarith only[ay,d1x1,d2x0]
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d1x2,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[d1x0,d5x0]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,high.eq,d1x1,d2x0,d3x0,d4x0,d5x1,d5x2]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,lm,high.eq,high.w5,d3x0,d4x0,d5x1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (171) with d7x0|d7x0
         ·rcases step53 k (426) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,ay,cm,ie,lm,high.eq,d0x0,d3x0,d6x0,d8x0]
          ·linarith only[h.bi,h.pay.pole.1,un,cm,hg,lm,high.eq,d1x1,d2x0,d4x0,d5x1,d7x0,d8x0]
         ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,high.eq,d1x2,d3x0,d4x0,d6x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (171) with d7x0|d7x0
         ·linarith only[h.bi,h.pay.pole.1,un,ya,cm,hg,ie,lm,high.eq,d3x0,d4x0,d6x0,d7x0]
         ·rcases step53 k (426) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,d3x0,d7x0,d8x0]
          ·rcases step53 w (685) with d9x0|d9x0
           ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,d4x0,d6x0,d7x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (172) with d10x0|d10x0
            ·linarith only[h.bi,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,high.w5,d4x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,high.eq,high.w5,d3x0,d4x0,d10x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (171) with d7x0|d7x0
         ·rcases step53 k (426) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,ay,cm,ie,lm,high.eq,d0x0,d3x0,d6x0,d8x0]
          ·linarith only[h.bi,h.pay.pole.1,un,cm,hg,lm,high.eq,d1x1,d2x0,d4x0,d5x1,d7x0,d8x0]
         ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,high.eq,d1x2,d3x0,d4x0,d6x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (171) with d7x0|d7x0
         ·linarith only[h.bi,h.pay.pole.1,un,ya,cm,hg,ie,lm,high.eq,d3x0,d4x0,d6x0,d7x0]
         ·rcases step53 k (426) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,d3x0,d7x0,d8x0]
          ·rcases step53 w (685) with d9x0|d9x0
           ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,d4x0,d6x0,d7x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (172) with d10x0|d10x0
            ·linarith only[h.bi,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,high.w5,d4x0,d8x0,d9x0,d10x0]
            ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,high.eq,high.w5,d3x0,d4x0,d10x0]
      ·linarith only[d1x1,d4x1]
