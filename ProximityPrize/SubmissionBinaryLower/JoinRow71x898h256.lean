import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x898h256:EvenRules53 256 ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y1:=h.q.hc;have y3:=h.q.hi;have o0:=h.bi;have o2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j2,f1⟩|⟨q1,j1,j2,f1⟩|⟨q1,j1,j2,f1⟩|⟨q1,j1,j2,f1⟩|⟨q1,j1,j2,f1⟩
   ·linarith only[y1,g9,o0,o2,yn,ay,ez,ezr,erz,az,q2,q1]
   ·rcases step53 k (-1) with q3|q3
    ·linarith only[y1,h.q.he.1,g9,o2,g3,un,yn,ez,ezr,q2,q3]
    ·rcases step53 r (0) with q5|q5
     ·linarith only[y1,y3,o0,g3,re,un,yn,ezr,q2,q3,q5]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
      ·linarith only[y1,g9,o0,g3,ut,yn,ez,erz,q2,q5,q0]
      ·linarith only[y1,g8,y3,g9,o0,o2,g3,ut,ay,erz,j1,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[y1,g9,o0,o2,g3,ut,ay,ez,q2,j1,j2,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[g8,q2,j1,j2,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[y1,y3,o0,o2,g3,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[y1,g8,y3,g9,o0,o2,g3,ut,erz,q3,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[y1,g9,o0,o2,g3,ut,ay,ez,q2,j1,j2,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[g8,q2,j1,j2,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[y1,y3,o0,o2,g3,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[y1,g8,y3,g9,o0,o2,g3,ut,erz,q3,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[y1,g9,o0,o2,g3,ut,ay,ez,q2,j1,j2,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[g8,q2,j1,j2,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[y1,y3,o0,o2,g3,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[y1,g8,y3,g9,o0,o2,g3,ut,erz,q3,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[y1,g9,o0,o2,g3,ut,ay,ez,q2,j1,j2,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[g8,q2,j1,j2,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[y1,y3,o0,o2,g3,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[y1,g8,y3,g9,o0,o2,g3,ut,erz,q3,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[y1,g9,o0,o2,g3,ut,ay,ez,q2,j1,j2,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[g8,q2,j1,j2,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[y1,y3,o0,o2,g3,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[y1,g8,y3,g9,o0,o2,g3,ut,erz,q3,q0]
  ·linarith only[y1,h.q.he.1,g9,h.q.hv.2,o0,un,ut,yn,ay,erz,az,q2]
  ·linarith only[y1,g8,g9,h.b0,o0,o2,un,ut,yn,kwz,q2]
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
  have g3:=h.pay.pole.1;have g7:=h.q.he.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y0:=h.q.hv.2;have y1:=h.q.hc;have y3:=h.q.hi;have y5:=h.q.ha;have o0:=h.bi;have o2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,j2,f1,g1,g2⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q3,j4⟩|⟨q3,j4,f0,f2⟩|⟨q3,j4,f0,f2⟩|⟨q3,j4,f0,f2,f8⟩|⟨q3,j4,f0,f2,f8⟩
    ·linarith only[o0,o2,av,yn,cm,hg,ie,lm,la,high.eq,q2,q1,q3]
    ·rcases step53 k (170) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith only[g8,g9,y0,y5,h.b0,o2,hg,high.eq,q2,q0]
      ·linarith only[g8,y5,q2,j4,q5,q0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith only[g8,y5,hg,high.eq,q2,q5,q0]
      ·rcases h.bucket hg with q4|⟨q4,j7⟩|⟨q4,j7⟩|⟨q4,j7⟩
       ·rcases step53 r (170) with q9|q9
        ·linarith only[g9,y0,y5,hg,lm,high.eq,j4,q9]
        ·linarith only[y1,o0,g3,ut,yn,high.eq,q2,q1,j4,f0,q0,q4,q9]
       ·linarith only[g8,g9,y0,y5,lm,q2,q4]
       ·linarith only[g8,g9,y0,y5,lm,q2,q4]
       ·linarith only[g8,g9,y0,y5,lm,q2,q4]
    ·rcases step53 k (170) with q5|q5
     ·rcases step53 w (341) with q0|q0
      ·linarith only[g8,g9,y5,h.b0,hg,la,high.eq,f0,q5,q0]
      ·linarith only[g8,g9,h.b0,o2,j4,q5,q0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith only[g8,y3,hg,high.eq,q2,q1,f0,q5,q0]
      ·rcases h.bucket hg with q4|⟨q4,j7⟩|⟨q4,j7⟩|⟨q4,j7⟩
       ·rcases step53 p (826) with q9|q9
        ·rcases step53 k (213) with q7|q7
         ·linarith only[g8,lm,high.eq,q1,j4,q0,q4,q7]
         ·linarith only[y1,g8,o0,g3,ut,yn,lm,high.eq,q2,q1,f2,q4,q9,q7]
        ·rcases step53 k (213) with q7|q7
         ·linarith only[g8,lm,high.eq,q1,j4,q0,q4,q7]
         ·rcases step53 p (836) with j0|j0
          ·rcases step53 w (341) with q6|q6
           ·linarith only[y1,g8,y3,y5,o0,g3,ut,yn,hg,high.eq,q1,q7,q6]
           ·linarith only[g8,lm,high.eq,q2,q1,j4,q4,q6]
          ·rcases step53 w (341) with q6|q6
           ·linarith only[y1,g8,y3,y5,o0,g3,ut,yn,hg,high.eq,q1,q7,q6]
           ·linarith only[g8,lm,high.eq,q2,q1,j4,q4,q6]
       ·linarith only[g8,g9,y0,y5,lm,q2,q4]
       ·linarith only[g8,g9,y0,y5,lm,q2,q4]
       ·linarith only[g8,g9,y0,y5,lm,q2,q4]
    ·linarith only[g9,y0,hg,ie,lm,high.eq,q2,j4]
    ·linarith only[g9,y0,hg,ie,lm,high.eq,q2,j4]
   ·linarith only[g8,y0,hg,high.eq,high.w2,q2,q1,j1]
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (102) with q5|q5
     ·linarith only[y1,g8,g9,o0,o2,un,ut,yn,hg,la,high.eq,q3,q5]
     ·linarith only[y1,g7,y3,g9,o0,o2,un,ut,ay,high.eq,q1,q3,q5]
    ·rcases h.mains60 high.toHigh53 with ⟨q5,j5⟩|⟨q5,j5,j6,j8⟩|⟨q5,j5,j6,j8⟩|⟨q5,j5,j6,j8,f9⟩|⟨q5,j5,j6,j8,f9⟩
     ·linarith only[y1,y0,h.b0,o0,uv,ay,ie,high.eq,high.w2,high.w5,q1,q3,q5]
     ·rcases h.vCases with q0|⟨q0,j9,f4,f5,f6,f3⟩
      ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,q2,q1,q3,j5,q0]
      ·linarith only[y1,y3,o0,g3,yn,ie,high.eq,q2,q1,q3,q0,j9,f3]
     ·rcases h.vCases with q0|⟨q0,j9,f4,f5,f6,f3⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q4,j7⟩|q4|⟨q4,j7,f7,g0⟩|⟨q4,j7,f7,g0⟩
       ·linarith only[q5,q4]
       ·linarith only[y3,high.eq,q2,q1,j5,j6,q0,q4]
       ·linarith only[y1,y3,o0,g3,ut,ay,high.eq,q2,q1,q3,j5,q0,f7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
        ·linarith only[y1,y3,o0,g3,ut,ay,high.eq,q2,q1,q3,j5,q0,q9]
        ·rcases step53 k (213) with q7|q7
         ·linarith only[g8,high.w5,q2,q1,q3,j5,q0,q7]
         ·rcases splitGap53 h.q.hp (by decide) (86) with j0|j0
          ·linarith only[y1,y3,o0,g3,ut,ya,high.eq,high.w5,q1,q0,q9,q7,j0]
          ·linarith only[y1,y3,o0,g3,ut,ay,high.eq,high.w5,q1,j5,q0,q7,j0]
      ·linarith only[y3,high.eq,high.w2,q2,q1,j6,q0,j9]
     ·rcases h.vCases with q0|⟨q0,j9,f4,f5,f6,f3⟩
      ·rcases step53 k (213) with q4|q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
        ·linarith only[g9,ay,ie,lm,high.eq,q2,q1,q3,q4,q9]
        ·rcases step53 r (172) with q7|q7
         ·linarith only[g9,ya,hg,ie,lm,q2,q9,q7]
         ·rcases step53 p (1652) with j0|j0
          ·rcases step53 e (0) with q6|q6
           ·linarith only[g9,ie,high.w5,q1,q3,q4,q7,q6]
           ·rcases step53 k (212) with q8|q8
            ·linarith only[g9,y0,ie,high.w5,q1,q3,q7,q8]
            ·linarith only[y1,y0,o0,g3,ut,ay,high.eq,high.w5,q1,j8,q0,j0,q6,q8]
          ·rcases step53 e (0) with q6|q6
           ·linarith only[g9,ie,high.w5,q1,q3,q4,q7,q6]
           ·rcases step53 k (212) with q8|q8
            ·linarith only[g9,y0,ie,high.w5,q2,q1,q3,q8]
            ·rcases step53 w (344) with j3|j3
             ·linarith only[y1,o0,g3,ut,hg,j6,q0,q9,q7,q6,q8,j3]
             ·linarith only[y1,o0,g3,ut,ay,high.eq,high.w5,q1,j6,q0,q6,q8,j3]
       ·rcases step53 w (342) with q9|q9
        ·linarith only[g7,hg,high.eq,q2,j5,q9]
        ·rcases step53 p (1691) with q7|q7
         ·rcases step53 a (3) with j0|j0
          ·linarith only[g9,ie,lm,high.eq,q2,q1,q9,j0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
           ·linarith only[ay,j0,q6]
           ·rcases splitGap53 h.q.hp (by decide) (86) with q8|q8
            ·linarith only[g9,ie,high.eq,high.w5,q1,j8,q4,q7,j0,q8]
            ·rcases step53 w (344) with j3|j3
             ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,q1,q0,q4,q8,j3]
             ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,high.w5,q1,q0,q4,j3]
         ·rcases step53 r (172) with j0|j0
          ·linarith only[g9,ie,lm,high.eq,q2,q1,q9,j0]
          ·rcases splitGap53 h.q.hp (by decide) (86) with q6|q6
           ·linarith only[y1,o0,g3,ut,ay,high.eq,high.w5,q1,j6,q0,q4,j0,q6]
           ·rcases step53 w (344) with q8|q8
            ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,q1,q0,q4,q6,q8]
            ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,high.w5,q1,q0,q4,q8]
      ·linarith only[ie,high.w2,j5,q0,j9]
     ·rcases h.vCases with q0|⟨q0,j9,f4,f5,f6,f3⟩
      ·rcases step53 k (213) with q4|q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
        ·linarith only[g9,ay,ie,lm,high.eq,q2,q1,q3,q4,q9]
        ·rcases step53 r (172) with q7|q7
         ·linarith only[g9,ya,hg,ie,lm,q2,q9,q7]
         ·rcases step53 p (1652) with j0|j0
          ·rcases step53 e (0) with q6|q6
           ·linarith only[g9,ie,high.w5,q1,q3,q4,q7,q6]
           ·rcases step53 k (212) with q8|q8
            ·linarith only[g9,y0,ie,high.w5,q1,q3,q7,q8]
            ·linarith only[y1,y0,o0,g3,ut,ay,high.eq,high.w5,q1,j8,q0,j0,q6,q8]
          ·rcases step53 e (0) with q6|q6
           ·linarith only[g9,ie,high.w5,q1,q3,q4,q7,q6]
           ·rcases step53 k (212) with q8|q8
            ·linarith only[g9,y0,ie,high.w5,q2,q1,q3,q8]
            ·rcases step53 w (344) with j3|j3
             ·linarith only[y1,o0,g3,ut,hg,j6,q0,q9,q7,q6,q8,j3]
             ·linarith only[y1,o0,g3,ut,ay,high.eq,high.w5,q1,j6,q0,q6,q8,j3]
       ·rcases step53 w (342) with q9|q9
        ·linarith only[g7,hg,high.eq,q2,j5,q9]
        ·rcases step53 p (1691) with q7|q7
         ·rcases step53 a (3) with j0|j0
          ·linarith only[g9,ie,lm,high.eq,q2,q1,q9,j0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
           ·linarith only[ay,j0,q6]
           ·rcases splitGap53 h.q.hp (by decide) (86) with q8|q8
            ·linarith only[g9,ie,high.eq,high.w5,q1,j8,q4,q7,j0,q8]
            ·rcases step53 w (344) with j3|j3
             ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,q1,q0,q4,q8,j3]
             ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,high.w5,q1,q0,q4,j3]
         ·rcases step53 r (172) with j0|j0
          ·linarith only[g9,ie,lm,high.eq,q2,q1,q9,j0]
          ·rcases splitGap53 h.q.hp (by decide) (86) with q6|q6
           ·linarith only[y1,o0,g3,ut,ay,high.eq,high.w5,q1,j6,q0,q4,j0,q6]
           ·rcases step53 w (344) with q8|q8
            ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,q1,q0,q4,q6,q8]
            ·linarith only[y1,g7,y3,o0,g3,ut,ay,high.eq,high.w5,q1,q0,q4,q8]
      ·linarith only[ie,high.w2,j5,q0,j9]
   ·linarith only[g7,y3,g9,o0,o2,un,ut,yn,lm,high.eq,high.w2,q1,j1]
   ·linarith only[g7,y3,g9,o0,o2,un,ut,yn,lm,high.eq,high.w2,q1,j1]
   ·linarith only[g7,y3,g9,o0,o2,un,ut,yn,cm,lm,high.eq,high.w2,j1]
