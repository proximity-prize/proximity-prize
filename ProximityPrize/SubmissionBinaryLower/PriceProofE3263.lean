import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE32new69:EvenRules53 32 ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,j5,j8,g9,y0⟩
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.so,un,ut,ue,yn,hg,hw,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,q1,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,q2,q1,j5,j8,y0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,q2,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q2,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,cm,hg,lm,high.w2,q2,q1]
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j2⟩|q0|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5⟩
    ·rcases h.uCases with q3|⟨q3,j4,j9,j7,g3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3,q4]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,yn,hg,la,high.eq,q4,q5]
       ·rcases h.vCases with q6|⟨q6,f3,g1,g0,g7,y3⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q2,q1,q4,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,g7]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,um,ay,hg,high.eq,q0,j9,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,lm,high.eq,q1,q0,q3,j9,q4]
    ·rcases step53 k (21) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (12) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,yn,hg,la,high.eq,q4,q5]
       ·rcases step53 a (0) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (1) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,hg,la,hw,high.eq,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,av,yn,high.eq,q1,q5,q6,q8]
        ·rcases step53 k (19) with q8|q8
         ·rcases step53 r (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,q5,q6,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,yn,la,high.eq,q1,q0,q8,q9]
         ·rcases h.vCases with q9|⟨q9,y4,o2,y5,o3,y6⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,yn,high.eq,q1,q0,q4,q5,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,yn,ie,la,high.eq,q1,q0,q5,q9,y5,y6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,q2,q1,q0,q3,q4]
     ·rcases h.vCases with q4|⟨q4,q7,j6,j3,f4,y1⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,yn,high.eq,q1,q0,q3,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,yn,high.eq,q2,q1,q0,q4,q5]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,q1,q0,q3,q4,y1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,q2,q1,q0,q4,y1,q5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q3]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 k (19) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,hg,high.eq,j2,q3,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,hg,high.eq,j2,q3,q4,q5]
      ·rcases h.mains60 high.toHigh53 with ⟨q5,f2⟩|⟨q5,f2,f7,f6⟩|⟨q5,f2,f7,f6⟩|⟨q5,f2,f7,f6,f8⟩|⟨q5,f2,f7,f6,f8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q1,j2,f1,q3,q4,f2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q1,j2,f1,q3,q4,f2]
       ·rcases step53 k (26) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q1,j2,f1,q4,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q1,j2,f1,q3,f2,q6]
       ·rcases step53 k (26) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q1,j2,f1,q4,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q1,j2,f1,q3,f2,q6]
    ·rcases h.vCases with q3|⟨q3,j4,j9,j7,g3,y2⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q5]
       ·rcases step53 w (43) with q6|q6
        ·rcases step53 k (21) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,q2,f1,q6,q8]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,f1,q6,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,hg,high.eq,j2,q3,q5,q6,q9]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,high.eq,f1,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q1,q3,q7,j6,q6,q8]
      ·rcases step53 a (2) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,f1,q5,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,q2,q1,q3,q7,q5,q6,q8]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,high.eq,f1,q6]
        ·rcases step53 p (58) with q8|q8
         ·rcases step53 e (0) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q3,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q2,q1,q3,q6,q9]
         ·rcases step53 e (0) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q3,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q2,q1,q3,q6,q9]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,q7,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,q2,q1,q3,q6,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,lm,high.eq,q1,j2,q3,q7,q5,q8,q9]
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q6,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q3,q8,q9]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,q7,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,q2,q1,q3,q6,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,lm,high.eq,q1,j2,q3,q7,q5,q8,q9]
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q6,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q3,q8,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j2,j4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,high.w2,j1]

theorem fixed69x810:EvenRules53 32 ⟨1600002000,787412158,-1599999000,620734352,455783559,-729247294,-629409867,0,182311824,1108634808,3472806,50069406,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,uv,uk,ez,q2,q1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,re,un,ez,erz,q2,q0]
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,q2,q0,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ezr,erz,q2,j1,q0,q3]
     ·rcases step53 e (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,q2,q0,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ez,erz,q2,j1,j8,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,kwz,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
  ·rcases step53 w (38) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,ya,cm,hg,ie,la,hw,high.eq,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,high.eq,q1,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j2⟩|q0|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,av,cm,hg,ie,high.eq,q2,q0,q3]
     ·rcases step53 k (19) with q4|q4
      ·rcases step53 e (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,q1,q4,q5]
       ·rcases splitGap53 h.q.hp (by decide) (12) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,un,cm,hg,q2,q1,q3,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,cm,hg,q2,q3,q5,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pos,un,cm,hg,ie,q2,q1,q3,q4]
    ·rcases step53 e (0) with q3|q3
     ·rcases h.bucket hg with q4|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,q2,q1,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,ie,hw,high.eq,q2,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q4]
     ·rcases splitGap53 h.q.hp (by decide) (12) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,la,high.eq,q2,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,q2,q1,q0,q3,q4]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·rcases step53 w (39) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,q2,q3,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,q2,q4,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,q2,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,cm,hg,high.eq,q2,f1]
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.vCases with q0|⟨q0,j2,f1,f5,g4,g5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,j4⟩|q3|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7⟩
     ·rcases h.cash67 with q4|⟨q4,q7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,ay,ie,lm,high.eq,q2,q1,q0,q3,q7,q5,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,ya,ie,lm,high.w5,q2,q1,q0,q3,q7,q5,q6,q8]
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,ie,high.eq,high.w5,q2,q1,q0,q3,q7,q5,q9]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,lm,high.eq,q2,q1,q0,q7,q5,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,q2,q1,q0,q7,q5,q6,q8]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ya,ie,lm,high.w5,q2,q1,q0,q7,q5,q6,q8]
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q8,q9]
          ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,q1,q0,q7,q5,q8,q9,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ie,high.eq,high.w5,q1,q0,q7,q5,q9,j0,d10x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,high.eq,high.w5,q2,q1,q0,q7,q5,j0]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·rcases h.cash67 with q5|⟨q5,f2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,lm,high.eq,q2,q1,q0,q3,q4,f2]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
       ·rcases step53 p (53) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,q2,q1,q7,j3,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,un,hg,ie,high.w2,q2,q5,q6]
       ·rcases step53 p (79) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q2,q1,q3,j3,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q2,q1,q0,q7,q5,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,q2,q1,q0,q3,q7,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j4,q5]
       ·rcases step53 k (26) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q2,q1,j4,j9,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q1,q0,j9,j3,q5,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j4,q5]
       ·rcases step53 k (26) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q2,q1,j4,j9,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q1,q0,j9,j3,q5,q6]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q2,q1,q0,j4,j7,q7,j6]
      ·rcases step53 w (44) with q5|q5
       ·rcases step53 p (59) with q6|q6
        ·rcases step53 e (0) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q7,q8]
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q2,q1,q0,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,q1,q0,j7,q5,q8,q9]
        ·rcases step53 e (0) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q7,q8]
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q2,q1,q0,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,q1,q0,q5,q6,q8,q9]
       ·rcases step53 b (0) with q6|q6
        ·rcases step53 p (42) with q8|q8
         ·rcases step53 e (0) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.eq,high.w5,q2,q1,q0,j7,q5,q6,q9]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q0,q7,q5,q9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,q1,q0,q7,q5,q9,j0]
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,q2,q0,j7,q7,q6,j0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,un,high.w5,q2,q1,q0,q7,q6,q8,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.w5,q2,q1,q0,q7,q6,q8,d11x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q7,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·rcases step53 k (26) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,q2,q1,q0,j3,q5,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,lm,high.eq,q1,q0,j4,j3,q6,q8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,q1,j9,q5,q6]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,q2,q1,q0,j3,q5,q6]
        ·rcases step53 k (26) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (12) with q9|q9
          ·rcases step53 w (45) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q1,q0,j3,q6,q8,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q1,q0,j3,q8,q9,j0]
          ·rcases step53 k (27) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q2,q1,j3,q9,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q2,q1,q0,j3,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·rcases step53 k (26) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,q2,q1,q0,j3,q5,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,lm,high.eq,q1,q0,j4,j3,q6,q8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,q1,j9,q5,q6]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,q2,q1,q0,j3,q5,q6]
        ·rcases step53 k (26) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (12) with q9|q9
          ·rcases step53 w (45) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q1,q0,j3,q6,q8,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q1,q0,j3,q8,q9,j0]
          ·rcases step53 k (27) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q2,q1,j3,q9,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q2,q1,q0,j3,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ie,high.eq,high.w2,q2,q1,q0,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ie,lm,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ie,lm,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,j1]

theorem fixed69x811:EvenRules53 32 ⟨69188205,44153737,-97759282,25021012,27674507,-44272810,-31876860,0,11068203,80936866,1082057,7288354,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,re,un,ez,erz,q2,q1]
   ·rcases step53 r (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,ezr,q2,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ezr,erz,q2,j1,q0,q3]
     ·rcases step53 e (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,q2,q0,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ez,erz,q2,j1,j8,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,kwz,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,j5,j8,g9,y0⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,ie,q2,q1,j5,j8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hw,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
  ·rcases step53 w (38) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,hw,high.eq,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,high.eq,q1,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j2⟩|q0|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,cm,hg,high.eq,q2,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,cm,hg,ie,q2,q1,q3]
    ·rcases h.bucket hg with q3|⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4⟩
     ·rcases step53 e (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,q2,q1,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,un,hg,high.eq,q2,q1,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,hw,high.eq,q2,q3,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,q2,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,q2,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,cm,hg,high.eq,q2,f1]
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.vCases with q0|⟨q0,j2,f1,f5,g4,g5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,j4⟩|q3|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7⟩
     ·rcases h.cash67 with q4|⟨q4,q7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,lm,high.eq,high.w5,q2,q1,q0,q3,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·rcases h.cash67 with q5|⟨q5,f2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,lm,high.eq,q2,q1,q0,q3,q4,f2]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
       ·rcases step53 p (53) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,q2,q1,q7,j3,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,hg,high.w2,q2,q5,q6]
       ·rcases step53 p (79) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q2,q1,q3,j3,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q2,q1,q0,q7,q5,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,lm,high.eq,q2,q1,q0,q3,q7,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q2,q1,j4,j9,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q2,q1,j4,j9,j3]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q2,q1,q0,j4,j7,q7,j6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (12) with q6|q6
        ·rcases step53 b (0) with q8|q8
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q9|q9
          ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
           ·rcases step53 k (26) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q2,q1,q0,q7,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,lm,high.eq,q1,q0,j7,q7,q8,j0,d10x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j7,q7,q8,q9,j0]
          ·rcases step53 w (45) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,q2,q0,j7,q6,q8,q9,j0]
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q6,j0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q7,d10x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q7,q8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j7,q7,q5,q6]
       ·rcases step53 k (27) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,high.eq,high.w5,q2,q1,q0,q7,q5,q6]
        ·rcases step53 e (0) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q7,q8]
         ·rcases step53 w (47) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,q0,q5,q6,q8,q9]
          ·rcases step53 r (27) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q0,q7,q9,j0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,q2,q1,q0,q8,d10x0,d11x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,q2,q1,q0,q8,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q7,d13x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q7,d12x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q2,q1,q0,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q2,q1,q0,j3]
    ·rcases h.mains60 high.toHigh53 with ⟨q3,j4⟩|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7,g3⟩|⟨q3,j4,j9,j7,g3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g4,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,high.w2,q2,q1,q0,j2,j7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q0,j2,j9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j2,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j2,j4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ie,lm,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ie,lm,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,j1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem cost703x74q3:EvenRules53 32 ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,ay,ezr,az,q2,q1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,ezr,erz,q2,q0]
   ·rcases step53 r (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,q2,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ezr,erz,q2,j1,q0,q3]
     ·rcases step53 e (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,q2,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,q2,j1,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,q2,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,q2,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,q2,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q2,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,q2,j1,j8,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,ya,ez,erz,q2,j1,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,q2,j1,j8,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,kwz,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,j5,j8,g9,y0⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,q2,q1,j5,j8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
  ·rcases step53 w (38) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,q1,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j2⟩|q0|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·rcases step53 r (27) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,ie,high.eq,q2,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,uv,ay,cm,hg,high.eq,q2,q0,q3,q4]
     ·rcases step53 k (19) with q4|q4
      ·rcases step53 e (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,q1,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,yn,cm,hg,la,high.eq,q2,q3,q5]
      ·rcases h.vCases with q5|⟨q5,f2,f7,f6,f8,g6⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,cm,hg,high.eq,q2,q3,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,f8]
    ·rcases h.bucket hg with q3|⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4⟩
     ·rcases step53 e (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,q2,q1,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,high.eq,q2,q1,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,q2,q3,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,q2,j2,q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,q2,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,q2,q4,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,q2,f1]
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.vCases with q0|⟨q0,j2,f1,f5,g4,g5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,j4⟩|q3|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7⟩
     ·rcases h.cash67 with q4|⟨q4,q7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (10) with q8|q8
         ·rcases step53 p (18) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,un,ie,lm,high.eq,q2,q1,q7,q6,q8,q9]
          ·rcases step53 k (26) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,q2,q1,q7,q5,q8,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q1,q0,q7,q6,q8,j0]
         ·rcases step53 w (43) with q9|q9
          ·rcases step53 k (26) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.pay.pos,un,yn,hg,ie,high.w2,q2,q7,q9,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,q1,q0,q7,q9,j0]
          ·rcases step53 a (2) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,q2,q1,q0,q7,q9,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,q2,q1,q0,q7,q6,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,q2,q1,q0,q7,q5,q6]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,ya,ie,high.eq,high.w5,q2,q1,q0,q7,q5,q6]
        ·rcases step53 T (40) with q8|q8
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q6,q9]
          ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,q1,q0,q7,q5,q6,q8,q9,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q1,q0,q7,q8,q9,j0,d10x0]
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,q2,q1,q7,q8,j0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,q2,q1,q0,q7,q8,d10x0]
         ·rcases splitGap53 h.modT (by decide) (10) with q9|q9
          ·rcases h.uCases with j0|⟨j0,g8,y7,y8,y9⟩
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q8,q9,j0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q6,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,q1,q0,q7,q9,j0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,ay,ie,high.eq,high.w5,q2,q1,q0,q7,q9,j0,d11x0]
          ·rcases step53 p (4) with j0|j0
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q2,q1,q7,q5,q6,j0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d10x0,d11x0]
             ·rcases step53 r (24) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,high.eq,high.w5,q6,d10x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,high.eq,high.w5,q2,q1,q0,q7,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q2,q1,q0,q9,j0,d13x0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q6,d10x0]
            ·rcases step53 p (6) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q2,q1,q7,q5,q6,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d12x0,d13x0]
               ·rcases step53 r (24) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,high.eq,high.w5,q6,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,high.eq,high.w5,q2,q1,q0,q7,j0,d10x0,d13x0,d14x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q2,q1,q0,q9,d15x0]
             ·rcases step53 w (45) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,q0,q5,q6,q9,d10x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q1,q0,q7,d10x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,high.eq,high.w5,q2,q1,q0,q9,d11x0,d13x0]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·rcases h.cash67 with q5|⟨q5,f2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q5]
       ·rcases step53 p (7) with q6|q6
        ·rcases step53 T (43) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,lm,high.eq,q2,q1,q3,f2,q6,q8]
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,q2,q1,q0,q3,f2,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,q1,q0,q3,f2,q6,q9]
        ·rcases step53 k (26) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,yn,ie,lm,high.eq,q2,q1,q0,q3,f2,q6,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,q1,q0,q3,f2,q8]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
       ·rcases step53 p (53) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,q2,q1,q7,j3,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,hg,high.w2,q2,q5,q6]
       ·rcases step53 p (79) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,q2,q1,q3,j3,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,q2,q1,q0,q7,q5,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,q2,q1,q0,q3,q7,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,q2,q1,j4,j9,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,q2,q1,j4,j9,j3]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j4,j7,q7,j6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (12) with q6|q6
        ·rcases step53 b (0) with q8|q8
         ·rcases step53 i (0) with q9|q9
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j0|j0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·rcases step53 a (2) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,q2,q1,q0,j7,q7,q8,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,un,ay,lm,high.w5,q2,q1,q0,j7,q8,q9,d10x0,d11x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j7,q7,q8,j0,d10x0]
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,q2,q0,j7,q6,q8,j0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q6,q9,d10x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q7,q9]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q7,q8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j7,q7,q5,q6]
       ·rcases step53 k (27) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,high.eq,high.w5,q2,q1,q0,q7,q5,q6]
        ·rcases step53 e (0) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q7,q8]
         ·rcases step53 w (47) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,q0,q5,q6,q8,q9]
          ·rcases step53 r (27) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q0,q7,q9,j0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,q2,q1,q0,q8,d10x0,d11x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,q2,q1,q0,q8,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q7,d13x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q7,d12x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q2,q1,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q2,q1,j3]
    ·rcases h.mains60 high.toHigh53 with ⟨q3,j4⟩|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7,g3⟩|⟨q3,j4,j9,j7,g3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g4,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,q2,q1,q0,j2,j7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q0,j2,j9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j2,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j2,j4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,j1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem cost703x74q4:EvenRules53 32 ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,ezr,erz,q2,q1]
   ·rcases step53 r (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,q2,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,q2,j1,q0,q3]
     ·rcases step53 e (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,q2,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,q2,j1,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,q2,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,ez,q2,j1,q3]
   ·rcases step53 w (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j5,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q0,q3]
   ·rcases step53 w (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j5,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,q2,j1,j8,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q2,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,j5,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,q2,j1,j8,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,kz,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,j5,j8,g9,y0⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,q2,q1,j5,j8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
  ·rcases step53 w (38) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,q1,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j2⟩|q0|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·rcases step53 r (27) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,ie,high.eq,q2,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,uv,ay,cm,hg,high.eq,q2,q0,q3,q4]
     ·rcases step53 k (19) with q4|q4
      ·rcases step53 e (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,q1,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,cm,hg,la,high.eq,q2,q1,q3,q5]
      ·rcases h.vCases with q5|⟨q5,f2,f7,f6,f8,g6⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,cm,hg,high.eq,q2,q3,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,f8]
    ·rcases h.bucket hg with q3|⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4⟩
     ·rcases step53 e (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,q2,q1,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,la,high.eq,q2,q1,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,q2,q3,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,q2,j2,q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,q2,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,q2,q4,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,q2,f1]
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.vCases with q0|⟨q0,j2,f1,f5,g4,g5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,j4⟩|q3|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7⟩
     ·rcases h.cash67 with q4|⟨q4,q7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (10) with q8|q8
         ·rcases step53 p (18) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,un,ie,lm,high.eq,q2,q1,q7,q6,q8,q9]
          ·rcases step53 k (26) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,q2,q1,q7,q5,q8,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q1,q0,q7,q6,q8,j0]
         ·rcases step53 w (43) with q9|q9
          ·rcases step53 k (26) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.pay.pos,un,yn,hg,ie,high.w2,q2,q7,q9,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,q1,q0,q7,q9,j0]
          ·rcases step53 a (2) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,q2,q1,q0,q7,q9,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,q2,q1,q0,q7,q6,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,q2,q1,q0,q7,q5,q6]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,ya,ie,lm,high.w5,q2,q1,q0,q7,q5,q6]
        ·rcases step53 T (40) with q8|q8
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q6,q9]
          ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,q1,q0,q7,q5,q6,q8,q9,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q1,q0,q7,q8,q9,j0,d10x0]
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,q2,q1,q7,q8,j0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,q2,q1,q0,q7,q8,d10x0]
         ·rcases splitGap53 h.modT (by decide) (10) with q9|q9
          ·rcases h.uCases with j0|⟨j0,g8,y7,y8,y9⟩
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q8,q9,j0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q6,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,q1,q0,q7,q9,j0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,ay,ie,high.eq,high.w5,q2,q1,q0,q7,q9,j0,d11x0]
          ·rcases step53 p (4) with j0|j0
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q2,q1,q7,q5,q6,j0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d10x0,d11x0]
             ·rcases step53 r (24) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,high.eq,high.w5,q6,d10x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,high.eq,high.w5,q2,q1,q0,q7,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q2,q1,q0,q9,j0,d13x0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q6,d10x0]
            ·rcases step53 p (6) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q2,q1,q7,q5,q6,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d12x0,d13x0]
               ·rcases step53 r (24) with d14x0|d14x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,high.eq,high.w5,q6,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,high.eq,high.w5,q2,q1,q0,q7,j0,d10x0,d13x0,d14x0,d15x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q2,q1,q0,q9,d15x0]
             ·rcases step53 w (45) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,q0,q5,q6,q9,d10x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q1,q0,q7,d10x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,high.eq,high.w5,q2,q1,q0,q9,d11x0,d13x0]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·rcases h.cash67 with q5|⟨q5,f2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q5]
       ·rcases step53 p (7) with q6|q6
        ·rcases step53 T (43) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,lm,high.eq,q2,q1,q3,f2,q6,q8]
         ·rcases step53 k (26) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,q2,q1,q0,q3,f2,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,q1,q0,q3,f2,q6,q9]
        ·rcases step53 k (26) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,yn,ie,lm,high.eq,q2,q1,q0,q3,f2,q6,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,q1,q0,q3,f2,q8]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
       ·rcases step53 p (53) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,q2,q1,q7,j3,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,hg,high.w2,q2,q5,q6]
       ·rcases step53 p (79) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,q2,q1,q3,j3,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,q2,q1,q0,q7,q5,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,q2,q1,q0,q3,q7,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,q2,q1,j4,j9,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,q2,q1,j4,j9,j3]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j4,j7,q7,j6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (12) with q6|q6
        ·rcases step53 b (0) with q8|q8
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q9|q9
          ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
           ·rcases step53 k (26) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q2,q1,q0,q7,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,q1,q0,j7,q7,q8,j0,d10x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j7,q7,q8,q9,j0]
          ·rcases step53 w (45) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,q2,q0,j7,q6,q8,q9,j0]
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q6,j0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q7,d10x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q7,q8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q2,q1,q0,j7,q7,q5,q6]
       ·rcases step53 k (27) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,high.eq,high.w5,q2,q1,q0,q7,q5,q6]
        ·rcases step53 e (0) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q7,q8]
         ·rcases step53 w (47) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,q0,q5,q6,q8,q9]
          ·rcases step53 r (27) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q0,q7,q9,j0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,q2,q1,q0,q8,d10x0,d11x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,q2,q1,q0,q8,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q7,d13x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q7,d12x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q2,q1,q0,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q2,q1,q0,j3]
    ·rcases h.mains60 high.toHigh53 with ⟨q3,j4⟩|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7,g3⟩|⟨q3,j4,j9,j7,g3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g4,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,q2,q1,q0,j2,j7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q0,j2,j9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j2,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j2,j4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,q1,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,j1]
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
theorem wide71PriceProofE3263x105r0:EvenRules53 32 ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,uv,av,uk,ay,ez,q2,q1,q0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.pay.pos,re,un,yn,q2,q0]
   ·rcases step53 k (-1) with q0|q0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ez,q2,q0]
    ·rcases h.vCases with q3|⟨q3,j4,j9,j7,g3,y2⟩
     ·rcases step53 r (0) with q4|q4
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,ut,yn,q2,q0,q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q2,j1,q3,q4,q5]
       ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,q0,q3,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,q2,j1,q3,j4,y2,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,rb,erz,az,hz.hw,q2]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ez,kwz,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t5:=h.q.hv.2;have t6:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
  ·rcases step53 w (1) with q1|q1
   ·rcases h.vCases with q0|⟨q0,j2,f1,f5,g4,g5⟩
    ·rcases step53 k (-1) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q4|q4
      ·linarith only[t6,t3,t5,h.q.hK,h.bi,h.so,t1,o8,uk,yn,hg,q0,q4]
      ·linarith only[h.q.hv.1,h.q.hs,re,ie,q1,q3,q4]
     ·rcases step53 b (0) with q4|q4
      ·linarith only[t6,h.q.hi,h.so,t1,o8,re,ue,yn,hg,hw,q0,q3,q4]
      ·linarith only[t6,h.bi,t1,re,un,ut,yn,hg,ie,q1,q0,q3,q4]
    ·rcases step53 w (-1) with q3|q3
     ·linarith only[t6,t3,t5,h.bi,h.so,t1,o8,yn,hg,q0,f1,g5,q3]
     ·linarith only[t6,t3,t5,h.bi,h.so,t1,o8,yn,hg,q2,q0,g5,q3]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·linarith only[t3,h.q.hv.1,t5,h.b0,h.so,q2,q1,q0]
    ·linarith only[t6,h.q.hv.1,t5,h.bi,h.so,t1,o8,ut,yn,hg,ie,q2,q0]
  ·linarith only[t6,t3,h.q.hi,t5,h.bi,h.so,t1,o8,av,yn,ay,hg,hw,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q2,f0⟩|⟨q2,f0,g2,f9⟩|⟨q2,f0,g2,f9⟩|⟨q2,f0,g2,f9,o0⟩|⟨q2,f0,g2,f9,o0⟩
  ·rcases h.uCases with q1|⟨q1,j1,j5,j8,g9⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,q1,q0]
    ·rcases step53 r (21) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q4]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,un,yn,cm,hg,high.w2,f0,q0,q3,q4]
     ·rcases h.bucket hg with q4|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
      ·rcases h.vCases with q5|⟨q5,f2,f7,f6,f8,g6⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q6|q6
        ·linarith only[h.q.he.2,q3,q6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
         ·rcases step53 k (21) with q9|q9
          ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
           ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,hg,ie,la,high.eq,q0,j0]
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q4,q6,q9,j0]
          ·rcases step53 r (22) with j0|j0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.ha,hg,high.eq,q9,j0,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,f0,q0,q4,q5,q6,j0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ay,high.eq,f0,q0,q4,q5,q8,q9,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,un,ay,high.eq,high.w5,f0,q0,q4,q5,q8,j0,d10x0]
         ·rcases step53 k (21) with q9|q9
          ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,q8,j0,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q4,q6,q9,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ya,hg,high.eq,q0,q8,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q4,q9,j0,d10x0]
          ·rcases h.cash67 with j0|⟨j0,g8⟩
           ·linarith only[q2,j0]
           ·rcases step53 r (23) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[ya,hg,high.eq,q8,q9,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,un,ya,ie,lm,high.w5,q0,q4,q5,q8,g8,d11x0]
            ·rcases splitGap53 h.q.hp (by decide) (11) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases step53 w (46) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ay,high.eq,q0,q4,q5,q9,g8,d13x0]
               ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q0,q4,q5,g8,d11x0,d12x0,d13x0]
              ·rcases step53 k (22) with d13x0|d13x0
               ·rcases step53 r (25) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q4,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,un,ay,ie,high.eq,q0,q4,d12x0,d13x0,d15x0]
               ·rcases step53 r (25) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q4,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d14x0,d15x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,un,ay,high.eq,q0,q4,q5,g8,d12x0,d13x0,d16x0]
                  ·linarith only[h.q.hc,h.q.hv.2,h.bi,un,ay,ie,high.eq,high.w5,q0,q4,q5,g8,d15x0,d16x0]
       ·linarith only[q2,f8]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,ie,lm,la,high.eq,q0,q4,q7]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,q5]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,un,ay,ie,lm,high.eq,high.w2,q0,q4,q7,q5]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,cm,ie,lm,la,high.eq,q0,q7]
   ·rcases h.cash67 with q0|⟨q0,j2⟩
    ·linarith only[q2,q0]
    ·rcases step53 r (22) with q3|q3
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,j5,q3]
     ·rcases h.bucket hg with q4|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,hg,high.eq,q2,q1,j5,j2,q6]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,uv,ay,high.eq,q2,f0,q1,q3,q4,q5,q6]
       ·rcases step53 k (21) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,q5,q8,q9]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q4,q6,q9]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ya,hg,high.eq,q2,q1,j2,q5,q9]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q4,q6,q8,q9]
        ·rcases step53 r (23) with q8|q8
         ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
          ·linarith only[hg,high.eq,j5,q6,q8,q9]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,uv,ie,lm,high.eq,q2,q1,j2,q4,q5,q8,q9]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q9|q9
          ·linarith only[h.q.he.2,q8,q9]
          ·rcases step53 w (46) with j0|j0
           ·rcases step53 r (24) with d10x0|d10x0
            ·rcases step53 k (22) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[ya,hg,high.eq,q5,q6,d10x0,d12x0]
              ·linarith only[q8,j0,d11x0,d12x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[hg,high.eq,j5,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.bi,uv,ay,ie,high.eq,high.w5,q2,f0,q1,q4,q9,d10x0,d12x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,uv,ay,high.eq,q2,q1,j2,q4,q6,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,uv,ay,high.eq,high.w5,q2,q1,j2,q4,j0,d10x0,d11x0]
           ·rcases step53 k (22) with d10x0|d10x0
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q4,j0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,ay,ie,high.eq,q2,q1,j2,q4,j0,d10x0,d12x0]
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q4,j0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,uv,ay,high.eq,q2,q1,j2,q4,j0,d10x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,uv,ay,ie,high.eq,high.w5,q2,q1,j2,q4,d12x0,d13x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,ie,lm,high.eq,q2,q1,j5,j2,q4,q7]
      ·rcases step53 w (129) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,high.eq,q2,q1,j5,j2,q4,q7,q5]
       ·rcases step53 p (3) with q6|q6
        ·rcases step53 r (65) with q8|q8
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,j5,q5,q8]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,ie,high.eq,q1,j2,q4,q7,q5,q6,q8]
        ·rcases step53 r (65) with q8|q8
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,j5,q5,q8]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,high.eq,high.w5,q2,q1,j2,q4,q7,q8]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,cm,ie,lm,high.eq,q2,q1,j5,j2,q7]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (12) with q0|q0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,ut,yn,cm,hg,la,high.eq,q1,q0]
    ·rcases h.bucket hg with q3|⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,q1,q0,q3]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,hw,high.eq,q1,q3,j4]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q1,q3]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q1,q3]
   ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
    ·rcases step53 p (53) with q3|q3
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,g2,f9,q1,q0,q3]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,g2,q1,q0,q3]
    ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,high.eq,f0,g2,q0,j2]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q0,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·rcases h.vCases with q5|⟨q5,f2,f7,f6,f8,g6⟩
       ·rcases step53 r (64) with q6|q6
        ·linarith only[h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ie,lm,la,high.w2,q0,j2,q3,q6]
        ·rcases splitMultiple53 hb0 (by decide) (7) with q8|q8
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,high.eq,q0,j2,q8]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,q0,j2,q4,q5,q6,q8]
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,high.eq,high.w2,q0,j2,q5,f2,g6]
      ·rcases step53 k (63) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,high.eq,q0,j2,q4,q5]
       ·rcases h.vCases with q6|⟨q6,f3,g1,g0,g7,y3⟩
        ·linarith only[h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,high.eq,f0,g2,q0,j2,q3,q4,q5,q6]
        ·linarith only[ya,q4,f3]
    ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,f0,g2,j2]
  ·rcases h.vCases with q1|⟨q1,j1,j5,j8,g9,y0⟩
   ·rcases step53 b (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
     ·linarith only[h.q.he.2,h.q.ha,hg,lm,f0,q1,q3]
     ·rcases h.bucket hg with q4|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
      ·rcases step53 a (2) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·linarith only[h.q.hi,ay,high.eq,f0,g2,q1,q3,q4,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,g2,q5,q8]
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,f0,f9,q1,q0,q3,q4,q5,q6,q8]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,g2,q0,q6]
        ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,lm,high.eq,high.w5,f0,f9,q1,q0,q4,q6]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,f0,q1,q0,q4,q7]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,f0,q1,q0,q4,q7]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,f0,q1,q0,q7]
    ·linarith only[h.q.he.2,h.bi,f0,q1,q0]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,g2,q1,j1]
  ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
   ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,f0,q1]
   ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·rcases h.vCases with q4|⟨q4,q7,j6,j3,f4,y1⟩
      ·rcases step53 k (21) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,f0,q3,q6]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q0,q5,q6]
       ·rcases step53 r (22) with q6|q6
        ·linarith only[h.q.hv.1,hg,ie,lm,high.eq,f0,q1,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·linarith only[ay,high.eq,f0,q0,q3,q6,q8]
         ·linarith only[h.q.he.1,ay,high.eq,f0,q0,q3,q8]
      ·linarith only[ie,high.w2,f0,q4,q7]
     ·rcases step53 k (21) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,f0,q4,q5]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q0,q4,q5]
      ·rcases h.vCases with q5|⟨q5,f2,f7,f6,f8,g6⟩
       ·rcases step53 r (23) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith only[h.q.he.1,hg,high.eq,f0,q4,q6,q8]
         ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.w5,f9,q0,q3,q5,q8]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·linarith only[h.q.he.2,q6,q8]
         ·rcases step53 w (46) with q9|q9
          ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
           ·linarith only[h.q.he.1,hg,high.eq,f0,q4,q9,j0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,f9,q0,q5,q8,q9,j0]
          ·rcases step53 k (22) with j0|j0
           ·rcases step53 r (25) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q9,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,q0,q9,j0,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,f0,j0,d13x0]
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,j0,d11x0,d13x0]
           ·rcases step53 r (25) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q9,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,f0,f9,d12x0]
              ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,f9,q0,q5,d11x0,d12x0]
       ·linarith only[ya,q3,f2]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,lm,high.eq,f0,q0,j2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,f0,q3]
     ·rcases step53 k (63) with q4|q4
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,f0,q0,q3,q4]
      ·rcases h.vCases with q5|⟨q5,f2,f7,f6,f8,g6⟩
       ·rcases step53 w (129) with q6|q6
        ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,high.eq,f0,q0,j2,q3,q5,q6]
        ·rcases step53 r (65) with q8|q8
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q0,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (32) with q9|q9
          ·linarith only[h.q.he.2,q8,q9]
          ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,q0,j2,q5,q9]
       ·linarith only[ie,high.w2,f0,q5,f2]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,ie,lm,high.eq,f0,j2]
  ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
   ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,f0,q1]
   ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·rcases h.vCases with q4|⟨q4,q7,j6,j3,f4,y1⟩
      ·rcases step53 k (21) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,f0,q3,q6]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q0,q5,q6]
       ·rcases step53 r (22) with q6|q6
        ·linarith only[h.q.hv.1,hg,ie,lm,high.eq,f0,q1,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·linarith only[ay,high.eq,f0,q0,q3,q6,q8]
         ·linarith only[h.q.he.1,ay,high.eq,f0,q0,q3,q8]
      ·linarith only[ie,high.w2,f0,q4,q7]
     ·rcases step53 k (21) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,f0,q4,q5]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q0,q4,q5]
      ·rcases h.vCases with q5|⟨q5,f2,f7,f6,f8,g6⟩
       ·rcases step53 r (23) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith only[h.q.he.1,hg,high.eq,f0,q4,q6,q8]
         ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.w5,f9,q0,q3,q5,q8]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
         ·linarith only[h.q.he.2,q6,q8]
         ·rcases step53 w (46) with q9|q9
          ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
           ·linarith only[h.q.he.1,hg,high.eq,f0,q4,q9,j0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,f9,q0,q5,q8,q9,j0]
          ·rcases step53 k (22) with j0|j0
           ·rcases step53 r (25) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q9,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,q0,q9,j0,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,f0,j0,d13x0]
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,j0,d11x0,d13x0]
           ·rcases step53 r (25) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q9,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,f0,f9,d12x0]
              ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,f9,q0,q5,d11x0,d12x0]
       ·linarith only[ya,q3,f2]
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,lm,high.eq,f0,q0,j2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,f0,q3]
     ·rcases step53 k (63) with q4|q4
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,f0,q0,q3,q4]
      ·rcases h.vCases with q5|⟨q5,f2,f7,f6,f8,g6⟩
       ·rcases step53 w (129) with q6|q6
        ·linarith only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,high.eq,f0,q0,j2,q3,q5,q6]
        ·rcases step53 r (65) with q8|q8
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q0,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (32) with q9|q9
          ·linarith only[h.q.he.2,q8,q9]
          ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,q0,j2,q5,q9]
       ·linarith only[ie,high.w2,f0,q5,f2]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,ie,lm,high.eq,f0,j2]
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
theorem pay72PriceProofE3263x48tr7:EvenRules53 32 ⟨10294349236,10084998224,-13488416163,3762856702,3930443816,-6310365163,-4633308661,5698783,1573317203,10722549372,139567346,7341867796,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,un,yn,ay,erz,az,q2,q1]
   ·rcases step53 w (0) with q0|q0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ezr,q2,q0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,j1,q0,q3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,q2,j1,q3]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q2,j1,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,q2,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q2,j1,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,q2,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q2,j1,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,q2,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q2,j1,j8,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,az,q2,j1,q0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,q2,j1,j8]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,q2]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,kwz,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,j5,j8,g9,y0⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,q1]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,q2,q1,j5,j8]
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q2,q1]
   ·rcases h.mains60 high.toHigh53 with ⟨q0,j2⟩|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5,g4⟩|⟨q0,j2,f1,f5,g4⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,un,yn,cm,hg,ie,high.eq,high.w2,q2,q1,q0,j2]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,cm,high.eq,high.w2,q2,q1,f1,f5]
    ·linarith only[h.q.he.2,h.q.ha,hg,lm,high.eq,high.w2,q2,j2]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q2,j2]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q2,j2]
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j2⟩|q0|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
      ·rcases step53 r (22) with q5|q5
       ·linarith only[h.q.hv.1,av,hg,ie,lm,q2,q0,q3,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,q0,q3,q4,q6]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,uv,ay,lm,high.eq,q1,q0,j2,q3,q4,q5,q6]
      ·rcases step53 k (22) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,hg,high.eq,q0,q3,q8]
         ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,q1,q4,q5,q6,q8]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,uv,ya,hg,high.eq,q0,q3,q6,q8]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q4,q5,q8]
       ·rcases splitGap53 h.q.hp (by decide) (12) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,q5,q6,q8]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,q1,q0,j2,q3,q4,q8]
        ·rcases step53 k (23) with q8|q8
         ·rcases h.cash67 with q9|⟨q9,y4⟩
          ·linarith only[q0,q9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j0|j0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,q1,q0,j2,q3,q5,j0,d10x0]
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,q1,q6,q8,j0,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,uv,ay,high.eq,q1,q0,j2,q3,q5,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q6,q8,d10x0]
         ·rcases step53 r (27) with q9|q9
          ·rcases splitGap53 h.q.hp (by decide) (13) with j0|j0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hv.1,av,hg,high.eq,q0,q3,q8,q9,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,q1,q0,j2,q3,q6,d10x0]
           ·linarith only[h.q.he.1,q9,j0]
          ·rcases step53 w (48) with j0|j0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,q1,q0,j2,q3,q8,q9,d10x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.so,uv,ay,high.eq,q1,q0,j2,q3,q8,j0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,q1,q0,j2,q3,q9,j0,d10x0,d11x0]
           ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
            ·linarith only[q0,d10x0]
            ·rcases step53 k (24) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,ay,ie,high.eq,high.w5,q1,q0,q3,j0,d10x1,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,uv,ay,high.eq,high.w5,q1,q0,q3,d10x1,d11x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,yn,hg,ie,la,high.eq,q3,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,un,ay,ie,lm,high.eq,high.w2,high.w5,q1,j2,q3,q4]
    ·rcases step53 k (21) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 w (38) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (1) with q6|q6
        ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,un,ut,yn,hg,ie,hw,high.eq,q6]
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,un,ut,av,yn,hg,ie,high.eq,q5,q6]
       ·rcases step53 e (0) with q6|q6
        ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,q1,q0,q4,q5,q6]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,yn,hg,la,high.eq,q4,q6]
      ·linarith only[h.q.hv.1,ie,high.eq,high.w5,q2,q1,q0,q3,q4]
     ·rcases h.vCases with q4|⟨q4,q7,j6,j3,f4,y1⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,high.eq,q1,q0,q3,q4,q5]
       ·rcases h.mains60 high.toHigh53 with ⟨q6,f3⟩|⟨q6,f3,g1,g0⟩|⟨q6,f3,g1,g0⟩|⟨q6,f3,g1,g0,g7⟩|⟨q6,f3,g1,g0,g7⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,high.eq,q2,q1,q0,q4,q5,q6,f3]
        ·rcases step53 p (79) with q8|q8
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,q2,q1,q0,q5,g0,q8]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,q2,q1,q4,q5,f3,q8]
        ·linarith only[h.q.hi,high.eq,q2,q1,q0,q4,f3,g1]
        ·linarith only[h.q.he.1,high.eq,q2,q1,q0,f3]
        ·linarith only[h.q.he.1,high.eq,q2,q1,q0,f3]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ie,high.eq,q1,q0,q3,q4,q5]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,yn,ie,high.eq,q2,q1,q0,q4,q5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[ay,j2,q3]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (13) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,high.eq,j2,q3,q4,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ie,high.eq,q1,q5,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,q4,q5,q6]
      ·rcases h.mains60 high.toHigh53 with ⟨q5,f2⟩|⟨q5,f2,f7,f6⟩|⟨q5,f2,f7,f6⟩|⟨q5,f2,f7,f6,f8⟩|⟨q5,f2,f7,f6,f8⟩
       ·linarith only[q0,q5]
       ·rcases h.vCases with q6|⟨q6,f3,g1,g0,g7,y3⟩
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q1,j2,f1,f5,q3,q4,f2,q6]
        ·linarith only[j2,f3]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q1,j2,f1,f5,q3,q4,f2]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q1,j2,f1,q3,q4,f6]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q1,j2,f1,q3,q4,f6]
    ·rcases h.vCases with q3|⟨q3,j4,j9,j7,g3,y2⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·linarith only[ay,j2,q4]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,hg,high.eq,f1,q5]
       ·rcases h.mains60 high.toHigh53 with ⟨q6,f3⟩|⟨q6,f3,g1,g0⟩|⟨q6,f3,g1,g0⟩|⟨q6,f3,g1,g0,g7⟩|⟨q6,f3,g1,g0,g7⟩
        ·linarith only[q0,q6]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q1,j2,f5,q3,q4,q5,f3,g1]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q8|q8
         ·rcases step53 k (27) with q9|q9
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j0|j0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (11) with d12x0|d12x0
              ·rcases step53 a (2) with d13x0|d13x0
               ·linarith only[h.q.hi,high.eq,q2,q1,q3,q5,f3,q9,d13x0]
               ·linarith only[h.q.hc,h.pay.pole.1,un,lm,high.w5,q1,f5,q3,q4,q5,d10x0,d11x0,d12x0,d13x0]
              ·linarith only[high.w5,q1,q3,q5,f3,q9,d11x0,d12x0]
             ·linarith only[h.q.he.2,q3,f3,d11x0]
            ·linarith only[h.q.he.2,h.bi,q3,f3,d10x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·linarith only[ya,high.eq,high.w5,q1,q3,q5,f3,q9,j0,d11x0]
             ·linarith only[h.q.he.2,q3,f3,d11x0]
            ·linarith only[h.q.he.2,h.bi,q3,f3,d10x0]
          ·rcases step53 e (0) with j0|j0
           ·linarith only[h.q.hi,q3,f3,j0]
           ·rcases splitGap53 h.q.hp (by decide) (12) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q1,f5,q3,q9,j0,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q1,f5,q3,q5,q8,j0,d10x0]
         ·rcases step53 k (27) with q9|q9
          ·linarith only[h.q.he.2,ya,high.eq,high.w5,q1,q3,q5,f3,q8,q9]
          ·rcases step53 e (0) with j0|j0
           ·linarith only[h.q.hi,q3,f3,j0]
           ·rcases step53 p (12) with d10x0|d10x0
            ·rcases step53 w (47) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,q3,q8,q9,j0,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·linarith only[h.q.he.2,ay,high.eq,high.w5,q1,q3,f3,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (13) with d13x0|d13x0
               ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q3,f3,d12x0,d13x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d14x0|d14x0
                ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,q1,q3,q5,j0,d10x0,d13x0,d14x0]
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,q1,q3,q5,j0,d14x0,d15x0,d16x0]
                  ·linarith only[h.q.he.2,q3,f3,d16x0]
                 ·linarith only[h.q.he.2,h.bi,q3,f3,d15x0]
            ·rcases step53 r (26) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q3,f3,q8,d11x0]
             ·rcases step53 w (47) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,q3,q8,q9,j0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d13x0|d13x0
               ·linarith only[h.q.he.2,ay,high.eq,high.w5,q1,q3,f3,d12x0,d13x0]
               ·rcases splitGap53 h.q.hp (by decide) (13) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q3,f3,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q1,q3,q5,j0,d10x0,d14x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q1,q3,q5,g0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q1,q3,q5,g0]
     ·linarith only[j2,j4]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,la,high.eq,q1,j1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,la,high.eq,q1,j1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,j1]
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
theorem pay71PriceProofE3263x90p0r1:EvenRules53 32 ⟨20000003000,9593024179,-10844062929,5504357498,4902621724,-10406978821,-6251455410,674416943,2095931998,12569770470,203489416,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩|⟨q1,j1,j5,j8⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ez,ezr,erz,az,q2,q1]
   ·rcases step53 k (-1) with q0|q0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,ezr,q2,q0]
    ·rcases step53 r (0) with q3|q3
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,q2,q0,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q2,j1,q3,q4]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q2,q3,q4,q5]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q2,j1,q5]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[h.q.he.2,q2,j1,j5,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,q2,q3,q4]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,q2,q0,q3,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[h.q.he.2,q2,j1,j5,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,q2,q3,q4]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,q0,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[h.q.he.2,q2,j1,j5,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,az,q2,q3,q4]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,q0,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,ez,erz,q2,j1,j8,q0,q3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q2,j1,j5,q0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,erz,q2,j1,j8,q0]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,ay,ez,erz,az,hz.hw,q2]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,ez,kwz,q2]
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
  rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
  ·rcases step53 w (38) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith only[h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,ie,la,hw,high.eq,q0]
    ·linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,q1,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j2⟩|q0|⟨q0,j2,f1,f5⟩|⟨q0,j2,f1,f5⟩
    ·rcases h.uCases with q3|⟨q3,j4,j9,j7,g3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·linarith only[q0,q3,q4]
      ·rcases step53 k (19) with q5|q5
       ·rcases step53 e (0) with q6|q6
        ·linarith only[h.q.hv.1,h.b0,h.so,ie,q1,q5,q6]
        ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,cm,hg,la,high.eq,q2,q4,q5,q6]
       ·linarith only[h.b0,h.bi,h.so,h.pay.pos,un,ay,cm,hg,ie,high.eq,q2,q1,q4,q5]
     ·rcases step53 r (27) with q4|q4
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,um,ay,cm,hg,ie,high.eq,q2,q0,j9,q4]
      ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ay,cm,hg,high.eq,q2,q0,q4]
    ·rcases h.bucket hg with q3|⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4⟩
     ·rcases step53 e (0) with q4|q4
      ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,q2,q1,q0,q3,q4]
      ·rcases splitGap53 h.q.hp (by decide) (12) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,un,ut,yn,hg,la,high.eq,q2,q4,q5]
       ·linarith only[high.eq,q1,q0,q3,q4,q5]
     ·linarith only[h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,la,hw,high.eq,q2,q3,j4]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q3]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[ay,j2,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·rcases step53 w (39) with q5|q5
       ·rcases step53 k (19) with q6|q6
        ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,high.eq,j2,q3,q4,q5,q6]
        ·rcases h.vCases with q8|⟨q8,o1,o4,o5,o6,o7⟩
         ·linarith only[h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,cm,hg,q2,q1,q3,q4,q6,q8]
         ·linarith only[j2,o1]
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q2,q3,q4,q5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases h.bucket hg with q6|⟨q6,f3⟩|⟨q6,f3⟩|⟨q6,f3⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,high.eq,q4,q5,q6]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hw,high.eq,q2,j2,q6]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hw,high.eq,q2,j2,q6]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hw,high.eq,q2,j2,q6]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,hg,high.eq,q2,q5]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,cm,hg,high.eq,q2,f1]
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.vCases with q0|⟨q0,j2,f1,f5,g4,g5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,j4⟩|q3|⟨q3,j4,j9,j7⟩|⟨q3,j4,j9,j7⟩
     ·rcases h.cash67 with q4|⟨q4,q7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,high.w5,q2,q1,q0,j4,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,yn,ie,lm,high.eq,q2,q1,q0,q3,q7]
      ·rcases step53 p (53) with q5|q5
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,q2,q1,q7,j3,q5]
       ·rcases step53 e (0) with q6|q6
        ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,yn,high.eq,q2,q1,q0,q7,j3,q6]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,q2,q1,j6,q5,q6]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,q2,q1,q0,q3,q7,j3]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,q3,q7]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,q3,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q2,q1,q0,j4,j9,j7,q7]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,q2,q1,j4,j9,j3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,q2,q1,j4,j9,j3]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3⟩|⟨q4,q7,j6,j3,f4⟩|⟨q4,q7,j6,j3,f4⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q2,q1,q0,j4,j7,q7,j6]
      ·rcases step53 b (0) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q6|q6
        ·rcases step53 k (27) with q8|q8
         ·rcases splitGap53 h.q.hp (by decide) (11) with q9|q9
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,lm,high.eq,q2,q1,q0,j7,q7,q5,q9]
          ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,q2,q1,q0,j7,q7,q5,q8,q9]
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q0,j7,q7,q5,q6,q8]
        ·rcases step53 k (27) with q8|q8
         ·linarith only[h.q.he.2,ya,high.eq,high.w5,q2,q1,q0,q7,q6,q8]
         ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,q1,q0,q7,q5,q6,q8]
       ·linarith only[h.q.he.2,h.bi,q0,q7,q5]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,q2,q1,j3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,q2,q1,j3]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,high.w2,q2,q1,q0,j2,g5]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,high.w2,q1,j1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,lm,high.eq,high.w2,q1,j1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,high.eq,high.w2,j1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeE32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p1:=prices ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p1⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨13440243269,9279136093,-23096053620,6222109502,5325922668,-2766965455,-6699838619,485304092,1851649309,5992779035,36803891,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p3⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  have p4:=prices ⟨56024,38811,-55071,21518,24385,-31137,-27847,185,9791,64197,1000,6226,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y62⟩⟩
  norm_num[Line53.total,Line53.offset] at p4
  have new1:=prices ⟨41025628,27133404,-25351288,11971899,9040154,-17053345,-12381862,681502,3752272,17435222,238121,7215172,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pointE32_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·have co_SpanE32new69:=prices ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,SpanE32new69⟩⟩
   norm_num[Line53.total,Line53.offset] at co_SpanE32new69
   linarith only[b.tn,gate.cross15,gate.crossFour68,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r7,band.cap,band.cc,mn,p2,co_SpanE32new69]
  ·linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,ri,mn,band.cap,band.cc,p2]
  ·intro db0 dt0 du0 ix0
   have locpi1:=prices ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cLocalE32At32x65_1⟩⟩
   norm_num[Line53.total,Line53.offset] at locpi1
   rcases band.layer32 rfl with layer|layer|layer
   ·rcases band.medium68 rfl with step710|step710|⟨step710,step711,step712⟩
    ·left;linarith only[gate.crossFour68,fit65.spread,fit65.volume,b.n1,b.p9,b.p11,b.p13,b.p16,b.dn,b.tn,b.r6,b.r7,band.cap,band.cc,mn,p3,p4,du0,ix0,locpi1,step710]
    ·left;linarith only[layer,step710]
    ·have taxU72x0:=prices ⟨10294349236,10084998224,-13488416163,3762856702,3930443816,-6310365163,-4633308661,5698783,1573317203,10722549372,139567346,7341867796,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE3263x48tr7⟩⟩
     norm_num[Line53.total,Line53.offset] at taxU72x0
     by_cases unitFail72:341668128000 - 1100000 * x 1 - 20000 * back - 1433000 * x 4 - 1403000 * x 5 + 1346750 * x 6≤0
     ·exact .inl unitFail72
     right
     refine ⟨?_,?_,?_⟩
     ·linarith only[gate.short41b,gate.cross15,fit65.volume,b.p9,b.p11,b.p13,b.p16,b.tn,b.r6,b.r7,band.cc,p3,p4,db0,du0,ix0,layer,step712,band.mn,taxU72x0,unitFail72]
     ·linarith only[gate.crossFour68,fit65.spread,fit65.volume,ri,b.n3,b.p9,b.p11,b.p13,b.p16,b.tn,b.r6,b.r7,band.cc,p4,db0,du0,ix0,layer,step712,band.mn,taxU72x0]
     ·linarith only[gate.crossFour68,fit65.spread,fit65.volume,ri,b.n3,b.p9,b.p11,b.p13,b.p16,b.tn,b.r6,b.r7,band.cc,p4,db0,du0,ix0,layer,step712,band.mn,taxU72x0]
   ·left;linarith only[b.hz,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p1,p2,layer]
   ·left;linarith only[b.hz,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,fit65.volume,mn,band.cc,p2,new1,locpi1,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·have locpi1:=prices ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cLocalE32At32x65_1⟩⟩
   norm_num[Line53.total,Line53.offset] at locpi1
   rcases band.layer32 rfl with layer|layer|layer
   ·have co_fixed69x810:=prices ⟨1600002000,787412158,-1599999000,620734352,455783559,-729247294,-629409867,0,182311824,1108634808,3472806,50069406,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x810⟩⟩
    norm_num[Line53.total,Line53.offset] at co_fixed69x810
    have co_fixed69x811:=prices ⟨69188205,44153737,-97759282,25021012,27674507,-44272810,-31876860,0,11068203,80936866,1082057,7288354,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x811⟩⟩
    norm_num[Line53.total,Line53.offset] at co_fixed69x811

    rcases  mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have price3x74q3:=prices ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cost703x74q3⟩⟩
     norm_num[Line53.total,Line53.offset] at price3x74q3
     right;right;right
     rcases band.medium68 rfl with step710|step710|⟨step710,step711,step712⟩
     ·linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r6,band.cap,band.cc,jn,ln,gm,failure,locpi1,roof,price3x74q3,band.mn,step710]
     ·linarith only[layer,step710]
     ·linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r6,band.cc,jn,ln,gm,failure,locpi1,roof,price3x74q3,band.mn,step711,step712]


    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have price3x74q3:=prices ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cost703x74q3⟩⟩
     norm_num[Line53.total,Line53.offset] at price3x74q3
     right;right;right
     rcases band.medium68 rfl with step710|step710|⟨step710,step711,step712⟩
     ·linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r6,band.cap,band.cc,jn,ln,gm,failure,locpi1,a2,price3x74q3,band.mn,step710]
     ·linarith only[layer,step710]
     ·linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p11,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r1,band.cc,mn,jn,ln,gm,failure,locpi1,layer,a0,a1,a2,price3x74q3,step712]
















   ·left;linarith only[b.tn,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p1,p2,jn,ln,gm,failure,layer]
   ·have price3x74q4:=prices ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cost703x74q4⟩⟩
    norm_num[Line53.total,Line53.offset] at price3x74q4
    have fresh71:=prices ⟨20000003000,9593024179,-10844062929,5504357498,4902621724,-10406978821,-6251455410,674416943,2095931998,12569770470,203489416,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE3263x90p0r1⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh71
    right;right;right
    rcases mv.roof.fst with roof72|roof72
    ·linarith only[gate.cross3,b.n0,b.n3,b.p9,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r6,band.cc,mn,new1,jn,ln,gm,failure,locpi1,layer,price3x74q4,fresh71,roof72]
    ·linarith only[gate.cross3,b.n0,b.n3,b.p9,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r6,band.cc,mn,new1,jn,ln,gm,failure,locpi1,layer,price3x74q4,fresh71,roof72]


  ·have extraWide105:=prices ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,wide71PriceProofE3263x105r0⟩⟩
   norm_num[Line53.total,Line53.offset] at extraWide105
   linarith only[b.tn,b.p13,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,fit65.area,fit65.range,band.cap,band.cc,p1,lm,b.n0,b.p17,b.r4,fit65.variation,gate.cross15,band.mn,jt,gn,failure,extraWide105]
