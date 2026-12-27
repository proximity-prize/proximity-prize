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
  have g3:=h.pay.pole.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y1:=h.q.hc;have y3:=h.q.hi;have o0:=h.bi;have o2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q4|q4|q4
  ·rcases h.zeros60 with ⟨q8,q3⟩|⟨q8,q3⟩|⟨q8,q3,q7,j5⟩|⟨q8,q3,q7,j5⟩|⟨q8,q3,q7,j5⟩|⟨q8,q3,q7,j5⟩|⟨q8,q3,q7,j5⟩
   ·linarith only[y1,y3,g9,o0,o2,un,yn,ay,erz,az,q4,q8]
   ·rcases step53 w (0) with q2|q2
    ·linarith only[y1,y3,g9,o0,g3,un,yn,ezr,kwz,q4,q2]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[y1,g9,o2,g3,un,ay,ez,erz,q4,q3,q2,q0]
     ·linarith only[y1,g8,y3,g9,o0,o2,g3,un,ay,q4,q3,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[y1,g9,o0,o2,g3,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[y1,g8,y3,o0,g3,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[y1,y3,o0,o2,g3,un,ay,ez,az,q4,q2,q0]
    ·linarith only[y1,g8,y3,g9,o0,o2,g3,un,ya,q4,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[y1,g9,o0,o2,g3,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[y1,g8,y3,o0,g3,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[y1,y3,o0,o2,g3,un,ay,ez,az,q4,q2,q0]
    ·linarith only[y1,g8,y3,g9,o0,o2,g3,un,ya,q4,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[y1,g9,o0,o2,g3,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[y1,g8,y3,o0,g3,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[y1,y3,o0,o2,g3,un,ay,ez,az,q4,q2,q0]
    ·linarith only[y1,g8,y3,g9,o0,o2,g3,un,ya,q4,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[y1,g9,o0,o2,g3,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[y1,g8,y3,o0,g3,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[y1,y3,o0,o2,g3,un,ay,ez,az,q4,q2,q0]
    ·linarith only[y1,g8,y3,g9,o0,o2,g3,un,ya,q4,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
    ·rcases step53 r (2) with q0|q0
     ·rcases step53 k (0) with q1|q1
      ·linarith only[y1,g9,o0,o2,g3,un,ay,ez,q4,q3,q7,q1]
      ·linarith only[y1,g8,y3,o0,g3,un,ay,ez,erz,q7,q0,q1]
     ·linarith only[y1,y3,o0,o2,g3,un,ay,ez,az,q4,q2,q0]
    ·linarith only[y1,g8,y3,g9,o0,o2,g3,un,ya,q4,q3,q2]
  ·linarith only[y1,h.q.he.1,y3,g9,o0,o2,un,ut,ay,erz,az,q4]
  ·linarith only[y1,g8,g9,h.b0,o0,o2,un,ut,yn,kwz,q4]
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
  have g3:=h.pay.pole.1;have g7:=h.q.he.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y0:=h.q.hv.2;have y3:=h.q.hi;have o0:=h.bi;have o2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
  ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
   ·linarith only[g8,g9,y0,h.q.ha,h.b0,o2,hg,high.eq,q4,q8]
   ·linarith only[g9,h.q.ha,o0,un,ut,yn,cm,hg,lm,high.eq,high.w2,q4,q8]
  ·rcases h.highCash64 high.toHigh53 with ⟨q8,q3⟩|q8|⟨q8,q3,q7,j5⟩|⟨q8,q3,q7,j5⟩
   ·linarith only[g7,h.b0,o0,o2,un,ay,cm,hg,ie,lm,high.eq,q4,q8]
   ·rcases step53 k (341) with q2|q2
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·rcases step53 w (614) with q1|q1
      ·rcases splitMultiple53 hb0 (by decide) (1) with q5|q5
       ·linarith only[g8,g9,o2,un,ut,yn,cm,hg,ie,la,hw,high.eq,q5]
       ·linarith only[y3,o0,un,ut,av,yn,cm,hg,ie,la,high.eq,q1,q5]
      ·rcases step53 e (0) with q5|q5
       ·linarith only[g9,h.b0,o2,un,ut,yn,cm,ie,high.eq,q8,q0,q1,q5]
       ·rcases splitGap53 h.q.hp (by decide) (204) with q6|q6
        ·linarith only[g8,g9,y0,h.q.ha,un,ut,yn,cm,hg,la,high.eq,q0,q6]
        ·linarith only[y3,o0,un,ut,yn,cm,la,high.eq,q8,q0,q1,q5,q6]
     ·linarith only[g9,y0,h.q.ha,h.b0,o2,ie,lm,high.w5,q2,q0]
    ·rcases h.vCases with q0|⟨q0,f3,f4,f5,f6,f7⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
      ·linarith only[g7,y3,o0,un,ut,yn,cm,hg,high.eq,q8,q2,q0,q1]
      ·linarith only[g7,y3,o0,un,ut,yn,cm,hg,high.eq,q4,q8,q0,q1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
      ·linarith only[y3,o0,g3,un,yn,cm,hg,ie,high.eq,q8,q2,q0,q1]
      ·linarith only[y3,o0,g3,un,yn,cm,hg,ie,high.eq,q4,q8,q0,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
    ·linarith only[ay,q3,q2]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (205) with q1|q1
      ·rcases step53 k (307) with q5|q5
       ·linarith only[g9,o0,o2,g3,un,cm,hg,ie,high.eq,q3,q2,q0,q5]
       ·rcases h.vCases with q6|⟨q6,f1,f8,f9,g0,g1⟩
        ·linarith only[y3,o0,g3,un,cm,hg,high.eq,q3,q2,q0,q1,q5,q6]
        ·linarith only[q3,f1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·linarith only[g7,h.b0,o0,o2,g3,un,ay,cm,hg,ie,high.eq,q1,q5]
       ·linarith only[g7,g9,h.b0,o0,o2,g3,un,cm,hg,q0,q1,q5]
     ·rcases h.mains60 high.toHigh53 with ⟨q1,j1⟩|⟨q1,j1,j6,j7⟩|⟨q1,j1,j6,j7⟩|⟨q1,j1,j6,j7,f0⟩|⟨q1,j1,j6,j7,f0⟩
      ·linarith only[q8,q1]
      ·linarith only[y3,o0,g3,un,cm,hg,ie,high.eq,q3,q7,q2,q0,j1]
      ·linarith only[y3,o0,g3,un,cm,hg,ie,high.eq,q3,q7,q2,q0,j1]
      ·rcases step53 k (426) with q5|q5
       ·linarith only[g9,o0,g3,un,cm,ie,lm,high.eq,q3,q7,q2,q0,q5]
       ·rcases step53 w (683) with q6|q6
        ·linarith only[g7,hg,high.eq,q3,j1,q6]
        ·linarith only[g7,y3,o0,g3,un,ay,cm,hg,ie,high.eq,q7,q5,q6]
      ·rcases step53 k (426) with q5|q5
       ·linarith only[g9,o0,g3,un,cm,ie,lm,high.eq,q3,q7,q2,q0,q5]
       ·rcases step53 w (683) with q6|q6
        ·linarith only[g7,hg,high.eq,q3,j1,q6]
        ·linarith only[g7,y3,o0,g3,un,ay,cm,hg,ie,high.eq,q7,q5,q6]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
    ·linarith only[ay,q3,q2]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
     ·linarith only[g8,g9,h.b0,o0,o2,g3,un,ay,cm,hg,high.eq,q7,q0]
     ·rcases h.vCases with q1|⟨q1,j1,j6,j7,f0,g2⟩
      ·rcases h.mains60 high.toHigh53 with ⟨q5,j2⟩|⟨q5,j2,j8,j9⟩|⟨q5,j2,j8,j9⟩|⟨q5,j2,j8,j9,f2⟩|⟨q5,j2,j8,j9,f2⟩
       ·linarith only[q8,q5]
       ·linarith only[y3,o0,g3,un,cm,hg,high.eq,q3,q2,q0,q1,j2,j8]
       ·linarith only[y3,o0,g3,un,ay,cm,hg,lm,high.eq,high.w5,q0,q1,j2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·rcases step53 k (426) with j0|j0
          ·linarith only[g9,o0,g3,un,ay,cm,ie,lm,high.eq,q4,q0,q6,j0]
          ·linarith only[o0,g3,un,cm,hg,lm,high.eq,q3,q2,q1,j2,q9,j0]
         ·linarith only[g7,y3,o0,g3,un,ay,cm,high.eq,q7,q0,q1,q6,q9]
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·linarith only[o0,g3,un,ya,cm,hg,ie,lm,high.eq,q0,q1,q6,q9]
         ·rcases step53 k (426) with j0|j0
          ·linarith only[g9,y0,o0,g3,un,ay,cm,ie,high.eq,high.w5,q0,q9,j0]
          ·rcases step53 w (685) with j3|j3
           ·linarith only[g7,y3,o0,g3,un,cm,hg,q1,q6,q9,j0,j3]
           ·rcases splitGap53 h.q.hp (by decide) (172) with j4|j4
            ·linarith only[o0,g3,un,ay,cm,hg,ie,high.eq,high.w5,q1,j0,j3,j4]
            ·linarith only[g7,y3,o0,g3,un,ay,cm,hg,high.eq,high.w5,q0,q1,j4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·rcases step53 k (426) with j0|j0
          ·linarith only[g9,o0,g3,un,ay,cm,ie,lm,high.eq,q4,q0,q6,j0]
          ·linarith only[o0,g3,un,cm,hg,lm,high.eq,q3,q2,q1,j2,q9,j0]
         ·linarith only[g7,y3,o0,g3,un,ay,cm,high.eq,q7,q0,q1,q6,q9]
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·linarith only[o0,g3,un,ya,cm,hg,ie,lm,high.eq,q0,q1,q6,q9]
         ·rcases step53 k (426) with j0|j0
          ·linarith only[g9,y0,o0,g3,un,ay,cm,ie,high.eq,high.w5,q0,q9,j0]
          ·rcases step53 w (685) with j3|j3
           ·linarith only[g7,y3,o0,g3,un,cm,hg,q1,q6,q9,j0,j3]
           ·rcases splitGap53 h.q.hp (by decide) (172) with j4|j4
            ·linarith only[o0,g3,un,ay,cm,hg,ie,high.eq,high.w5,q1,j0,j3,j4]
            ·linarith only[g7,y3,o0,g3,un,ay,cm,hg,high.eq,high.w5,q0,q1,j4]
      ·linarith only[q3,j1]
