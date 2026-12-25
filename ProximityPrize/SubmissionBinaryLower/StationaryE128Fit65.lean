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
theorem capE128spreadx65:EvenRules53 128 ⟨500000450,258697841,-347355571,136879242,103460711,-96409151,-137011001,7596276,33682650,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,yn,erz,kz]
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
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.so,un,ut,ue,yn,hg,hw,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,re,un,ut,yn,hg,d3x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,hw,d2x0,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,yn,hg,hw,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d1x0,d3x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,hg,d1x0,d1x2,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,hg,d1x0,d2x0,d3x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ut,uv,yn,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,d0x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,ie,d1x0,d2x0,d3x0,d3x3]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,d3x0]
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
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x2]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[d4x0,d5x0]
       ·linarith only[h.q.hi,high.eq,d0x0,d1x0,d2x0,d4x1,d4x2,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d3x0,d4x1,d5x1,d5x2]
       ·rcases step53 b (0) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0,d6x0]
        ·linarith only[h.q.he.2,h.bi,d0x0,d4x1,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x2,d5x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,d0x0,d2x0,d3x0,d5x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x2,d5x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,d0x0,d2x0,d3x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 r (256) with d3x0|d3x0
     ·linarith only[h.bi,h.so,un,ut,yn,ie,lm,la,high.eq,d0x0,d2x0,d2x1,d3x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ay,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,high.eq,d0x0,d2x0,d2x1,d4x1,d4x2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith only[ay,d4x1,d5x0]
       ·rcases step53 k (256) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,d2x0,d2x1,d3x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d2x0,d2x1,d5x0,d6x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
