import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x898h128:EvenRules53 128 ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩:=by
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
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.pay.pole.1,un,yn,ez,ezr,d0x0,d2x0]
    ·rcases step53 r (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ez,erz,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,erz,d1x1,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.he.2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,d0x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,d2x0,d4x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hr,h.b0,h.bi,h.so,un,ut,ue,yn,hg,ie,hw]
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
  ·rcases step53 r (102) with d1x0|d1x0
   ·linarith only[h.q.hv.1,h.q.ha,h.so,un,ut,yn,cm,hg,ie,la,high.eq,d0x0,d1x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,hg,d0x0,d1x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.bi,uv,ay,ie,high.eq,high.w2,high.w5,d0x0,d1x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,d0x0,d1x0,d2x1,d2x2,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,high.w2,d0x0,d1x0,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,d2x1,d3x0,d4x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d2x0,d5x0]
       ·linarith only[h.q.hi,high.eq,d1x0,d2x1,d2x2,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d5x1,d5x2]
       ·rcases step53 a (2) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0,d6x0]
        ·rcases step53 p (378) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hi,d2x1,d3x0,d8x0]
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x1,d3x0,d4x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d4x0,d8x0,d9x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith only[h.q.hi,d2x1,d3x0,d8x0]
          ·rcases step53 k (106) with d9x0|d9x0
           ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x1,d3x0,d4x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d4x0,d8x0,d9x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (43) with d5x0|d5x0
       ·rcases step53 k (106) with d6x0|d6x0
        ·rcases step53 r (86) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[ay,high.eq,d0x0,d1x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.w5,d0x0,d1x0,d3x0,d5x0,d7x0,d8x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,lm,high.eq,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0]
       ·rcases step53 k (106) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·rcases step53 w (173) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d3x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d6x0,d7x0]
     ·linarith only[ie,high.w2,d2x1,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (43) with d5x0|d5x0
       ·rcases step53 k (106) with d6x0|d6x0
        ·rcases step53 r (86) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.eq,d0x0,d1x0,d3x0,d4x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[ay,high.eq,d0x0,d1x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.w5,d0x0,d1x0,d3x0,d5x0,d7x0,d8x0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,lm,high.eq,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0]
       ·rcases step53 k (106) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·rcases step53 w (173) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,d1x0,d3x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d1x0,d3x0,d6x0,d7x0]
     ·linarith only[ie,high.w2,d2x1,d3x0,d3x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
