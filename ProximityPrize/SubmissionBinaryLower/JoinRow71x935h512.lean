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
  rcases cost with q4|q4|q4
  ·rcases h.zeros60 with ⟨q8,q3⟩|⟨q8,q3⟩|⟨q8,q3,q7,j4⟩|⟨q8,q3,q7,j4⟩|⟨q8,q3,q7,j4⟩|⟨q8,q3,q7,j4⟩|⟨q8,q3,q7,j4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,yn,ay,erz,az,q4,q8]
   ·rcases step53 w (0) with q2|q2
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ezr,kwz,q4,q2]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,q4,q3,q2,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,q4,q3,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,q4,q2,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,q4,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,q4,q2,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,q4,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,q4,q2,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,q4,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,q4,q2,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,q4,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ay,ez,az,q4,q2,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,q4,q3,q2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ay,erz,az,q4]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kwz,q4]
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
  rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
  ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q4,q8]
   ·linarith only[h.q.hv.1,h.q.ha,h.bi,un,ut,yn,cm,hg,lm,high.eq,high.w2,q4,q8]
  ·rcases h.highCash64 high.toHigh53 with ⟨q8,q3⟩|q8|⟨q8,q3,q7,j4⟩|⟨q8,q3,q7,j4⟩
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,un,ay,cm,hg,ie,lm,high.eq,q4,q8]
   ·rcases step53 k (341) with q2|q2
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·rcases step53 w (614) with q1|q1
      ·rcases splitMultiple53 hb0 (by decide) (1) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,cm,hg,ie,la,hw,high.eq,q5]
       ·linarith only[h.q.hi,h.bi,un,ut,av,yn,cm,hg,ie,la,high.eq,q1,q5]
      ·rcases step53 e (0) with q5|q5
       ·linarith only[h.q.hv.1,h.b0,h.so,un,ut,yn,cm,ie,high.eq,q8,q0,q1,q5]
       ·rcases splitGap53 h.q.hp (by decide) (204) with q6|q6
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,yn,cm,hg,la,high.eq,q0,q6]
        ·linarith only[h.q.hi,h.bi,un,ut,yn,cm,la,high.eq,q8,q0,q1,q5,q6]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,q2,q0]
    ·rcases h.vCases with q0|⟨q0,f2,f3,f4,f5,f6⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
      ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,yn,cm,hg,high.eq,q8,q2,q0,q1]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,un,ut,yn,cm,hg,high.eq,q4,q8,q0,q1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,yn,cm,hg,ie,high.eq,q8,q2,q0,q1]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,yn,cm,hg,ie,high.eq,q4,q8,q0,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
    ·linarith only[ay,q3,q2]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (205) with q1|q1
      ·rcases step53 k (307) with q5|q5
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,q3,q2,q0,q5]
       ·rcases h.vCases with q6|⟨q6,f0,f7,f8,f9,g0⟩
        ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,high.eq,q3,q2,q0,q1,q5,q6]
        ·linarith only[q3,f0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,q1,q5]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,q0,q1,q5]
     ·rcases h.mains60 high.toHigh53 with ⟨q1,j1⟩|⟨q1,j1,j5,j6⟩|⟨q1,j1,j5,j6⟩|⟨q1,j1,j5,j6,j9⟩|⟨q1,j1,j5,j6,j9⟩
      ·linarith only[q8,q1]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,ie,high.eq,q3,q7,q2,q0,j1]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,ie,high.eq,q3,q7,q2,q0,j1]
      ·rcases step53 k (426) with q5|q5
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,cm,ie,lm,high.eq,q3,q7,q2,q0,q5]
       ·rcases step53 w (683) with q6|q6
        ·linarith only[h.q.he.1,hg,high.eq,q3,j1,q6]
        ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,q7,q5,q6]
      ·rcases step53 k (426) with q5|q5
       ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,cm,ie,lm,high.eq,q3,q7,q2,q0,q5]
       ·rcases step53 w (683) with q6|q6
        ·linarith only[h.q.he.1,hg,high.eq,q3,j1,q6]
        ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,q7,q5,q6]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
    ·linarith only[ay,q3,q2]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,q7,q0]
     ·rcases h.vCases with q1|⟨q1,j1,j5,j6,j9,g1⟩
      ·rcases h.mains60 high.toHigh53 with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f1⟩|⟨q5,j2,j7,j8,f1⟩
       ·linarith only[q8,q5]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,high.eq,q3,q2,q0,q1,j2,j7]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,lm,high.eq,high.w5,q0,q1,j2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·rcases step53 k (426) with j0|j0
          ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,ay,cm,ie,lm,high.eq,q4,q0,q6,j0]
          ·linarith only[h.bi,h.pay.pole.1,un,cm,hg,lm,high.eq,q3,q2,q1,j2,q9,j0]
         ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,high.eq,q7,q0,q1,q6,q9]
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·linarith only[h.bi,h.pay.pole.1,un,ya,cm,hg,ie,lm,high.eq,q0,q1,q6,q9]
         ·rcases step53 k (426) with j0|j0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,q0,q9,j0]
          ·rcases step53 w (685) with j3|j3
           ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,q1,q6,q9,j0,j3]
           ·rcases splitGap53 h.q.hp (by decide) (172) with d10x0|d10x0
            ·linarith only[h.bi,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,high.w5,q1,j0,j3,d10x0]
            ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,high.eq,high.w5,q0,q1,d10x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·rcases step53 k (426) with j0|j0
          ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,un,ay,cm,ie,lm,high.eq,q4,q0,q6,j0]
          ·linarith only[h.bi,h.pay.pole.1,un,cm,hg,lm,high.eq,q3,q2,q1,j2,q9,j0]
         ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,high.eq,q7,q0,q1,q6,q9]
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·linarith only[h.bi,h.pay.pole.1,un,ya,cm,hg,ie,lm,high.eq,q0,q1,q6,q9]
         ·rcases step53 k (426) with j0|j0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,q0,q9,j0]
          ·rcases step53 w (685) with j3|j3
           ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,q1,q6,q9,j0,j3]
           ·rcases splitGap53 h.q.hp (by decide) (172) with d10x0|d10x0
            ·linarith only[h.bi,h.pay.pole.1,un,ay,cm,hg,ie,high.eq,high.w5,q1,j0,j3,d10x0]
            ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,hg,high.eq,high.w5,q0,q1,d10x0]
      ·linarith only[q3,j1]
