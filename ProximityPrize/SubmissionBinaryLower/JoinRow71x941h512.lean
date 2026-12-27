import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x941h512:EvenRules53 512 ⟨5301686828,2423341544,-2753706240,1299326419,961183006,-2260502405,-1293607833,166213414,1800000000020,2753736250,0,1800000000020,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q8,q4⟩|⟨q8,q4⟩|⟨q8,q4,q6,j3⟩|⟨q8,q4,q6,j3⟩|⟨q8,q4,q6,j3⟩|⟨q8,q4,q6,j3⟩|⟨q8,q4,q6,j3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,yn,ay,ez,ezr,erz,az,q3,q8]
   ·rcases step53 w (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ezr,kwz,q3,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,ezr,q4,q1,q0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
      ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,ut,ez,erz,q3,q1,q0,q2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ay,q3,q4,q2]
   ·rcases step53 w (1) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q3,q4,q6,q0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,erz,q3,q6,q1,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q3,q6,q1,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,q3,q1,q0]
   ·rcases step53 w (1) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q3,q4,q6,q0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,erz,q3,q6,q1,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q3,q6,q1,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,q3,q1,q0]
   ·rcases step53 w (1) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q3,q4,q6,q0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,erz,q3,q6,q1,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q3,q6,q1,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,q3,q1,q0]
   ·rcases step53 w (1) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q3,q4,q6,q0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,erz,q3,q6,q1,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q3,q6,q1,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,q3,q1,q0]
   ·rcases step53 w (1) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q3,q4,q6,q0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,erz,q3,q6,q1,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q3,q6,q1,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,q3,q1,q0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,erz,az,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hr,h.b0,h.bi,h.so,un,ut,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (170) with q3|q3
  ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q8]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,cm,hg,lm,high.eq,high.w2,q3,q8]
  ·rcases h.highCash64 high.toHigh53 with ⟨q8,q4⟩|q8|⟨q8,q4,q6,j3⟩|⟨q8,q4,q6,j3⟩
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,av,ay,cm,hg,ie,lm,high.eq,q3,q8]
   ·rcases step53 k (341) with q1|q1
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·rcases step53 w (614) with q2|q2
      ·rcases splitMultiple53 hb0 (by decide) (1) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.so,un,ut,yn,cm,hg,ie,la,hw,high.eq,q5]
       ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,av,yn,cm,hg,ie,high.eq,q2,q5]
      ·rcases step53 e (0) with q5|q5
       ·linarith only[h.q.hv.1,h.b0,h.so,un,ut,yn,cm,ie,high.eq,q8,q0,q2,q5]
       ·rcases splitGap53 h.q.hp (by decide) (204) with q7|q7
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,yn,cm,hg,la,high.eq,q0,q7]
        ·linarith only[h.q.hi,h.bi,un,ut,yn,cm,la,high.eq,q8,q0,q2,q5,q7]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,q1,q0]
    ·rcases h.vCases with q0|⟨q0,f2,f3,f4,f5,j8⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,yn,cm,hg,high.eq,q8,q1,q0,q2]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,yn,cm,hg,high.eq,q3,q8,q0,q2]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,yn,cm,hg,ie,high.eq,q8,q1,q0,j8,q2]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,yn,cm,hg,ie,high.eq,q3,q8,q0,j8,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
    ·linarith only[ay,q4,q1]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (205) with q2|q2
      ·rcases step53 k (307) with q5|q5
       ·rcases step53 r (410) with q7|q7
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,q4,q0,q7]
        ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hg,high.eq,q1,q2,q5,q7]
       ·rcases h.vCases with q7|⟨q7,f0,f6,f7,f8,f9⟩
        ·linarith only[h.q.hi,h.bi,h.pay.pole.1,ut,ya,cm,hg,high.eq,q1,q0,q2,q5,q7]
        ·linarith only[q4,f0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,high.eq,q2,q5]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ya,cm,hg,high.eq,q0,q5]
     ·rcases h.mains60 high.toHigh53 with ⟨q2,j0⟩|⟨q2,j0,j4,j5⟩|⟨q2,j0,j4,j5⟩|⟨q2,j0,j4,j5,j9⟩|⟨q2,j0,j4,j5,j9⟩
      ·linarith only[q8,q2]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,ut,cm,hg,ie,high.eq,q4,q6,q1,q0,j0]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,ut,ya,cm,hg,ie,high.eq,q6,q1,q0,j0]
      ·rcases step53 k (426) with q5|q5
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,ut,cm,ie,lm,high.eq,q4,q6,q1,q0,q5]
       ·rcases step53 w (683) with q7|q7
        ·linarith only[h.q.he.1,hg,high.eq,q4,j0,q7]
        ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,cm,hg,ie,high.eq,q6,q1,q5,q7]
      ·rcases step53 k (426) with q5|q5
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,ut,cm,ie,lm,high.eq,q4,q6,q1,q0,q5]
       ·rcases step53 w (683) with q7|q7
        ·linarith only[h.q.he.1,hg,high.eq,q4,j0,q7]
        ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,cm,hg,ie,high.eq,q6,q1,q5,q7]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
    ·linarith only[ay,q4,q1]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hg,high.eq,q6,q0]
     ·rcases h.vCases with q2|⟨q2,j0,j4,j5,j9,g0⟩
      ·rcases h.mains60 high.toHigh53 with ⟨q5,j1⟩|⟨q5,j1,j6,j7⟩|⟨q5,j1,j6,j7⟩|⟨q5,j1,j6,j7,f1⟩|⟨q5,j1,j6,j7,f1⟩
       ·linarith only[q8,q5]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,ut,cm,hg,high.eq,q4,q1,q0,q2,j1,j6]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,ut,ay,cm,hg,lm,high.eq,q1,q0,q2,j1]
       ·rcases splitGap53 h.q.hp (by decide) (171) with q7|q7
        ·rcases step53 k (426) with q9|q9
         ·linarith only[h.bi,h.pay.pole.1,ut,ay,cm,hg,ie,lm,high.eq,q3,q0,q2,q9]
         ·linarith only[h.bi,h.pay.pole.1,ut,cm,hg,lm,high.eq,q4,q1,q2,j1,q7,q9]
        ·rcases step53 k (426) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,cm,ie,high.eq,high.w5,q0,q7,q9]
         ·rcases step53 w (685) with j2|j2
          ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,cm,hg,high.eq,q2,q7,q9,j2]
          ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,cm,hg,high.eq,high.w5,q2,q9,j2]
       ·rcases splitGap53 h.q.hp (by decide) (171) with q7|q7
        ·rcases step53 k (426) with q9|q9
         ·linarith only[h.bi,h.pay.pole.1,ut,ay,cm,hg,ie,lm,high.eq,q3,q0,q2,q9]
         ·linarith only[h.bi,h.pay.pole.1,ut,cm,hg,lm,high.eq,q4,q1,q2,j1,q7,q9]
        ·rcases step53 k (426) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,cm,ie,high.eq,high.w5,q0,q7,q9]
         ·rcases step53 w (685) with j2|j2
          ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,cm,hg,high.eq,q2,q7,q9,j2]
          ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,cm,hg,high.eq,high.w5,q2,q9,j2]
      ·linarith only[q4,j0]
