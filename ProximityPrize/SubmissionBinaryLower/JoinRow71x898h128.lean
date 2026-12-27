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
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j1,j5⟩|⟨q3,q5,j1,j5⟩|⟨q3,q5,j1,j5⟩|⟨q3,q5,j1,j5⟩|⟨q3,q5,j1,j5⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,yn,ay,ez,ezr,erz,az,q2,q3]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.pay.pole.1,un,yn,ez,ezr,q2,q4]
    ·rcases step53 r (0) with q0|q0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,un,yn,ezr,q2,q4,q0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ez,erz,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,erz,q5,q1]
   ·rcases step53 k (0) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,q5,j1,q4]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q2,q5,j1,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q4,q1]
   ·rcases step53 k (0) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,q5,j1,q4]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q2,q5,j1,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q4,q1]
   ·rcases step53 k (0) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,q5,j1,q4]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q2,q5,j1,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q4,q1]
   ·rcases step53 k (0) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,q5,j1,q4]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q2,q5,j1,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q4,q1]
   ·rcases step53 k (0) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,q5,j1,q4]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[h.q.he.2,q2,q5,j1,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q4,q1]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,erz,az,q2]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kwz,q2]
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
  rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
  ·rcases step53 r (102) with q3|q3
   ·linarith only[h.q.hv.1,h.q.ha,h.so,un,ut,yn,cm,hg,ie,la,high.eq,q2,q3]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,hg,q2,q3]
  ·rcases h.bucket hg with q3|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q4,q6⟩|⟨q4,q6,j4,j7⟩|⟨q4,q6,j4,j7⟩|⟨q4,q6,j4,j7,f3⟩|⟨q4,q6,j4,j7,f3⟩
    ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.bi,uv,ay,ie,high.eq,high.w2,high.w5,q2,q3,q4]
    ·rcases h.vCases with q0|⟨q0,j2,j8,j9,f0,j6⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,q2,q3,q6,j4,q1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,high.eq,q2,q3,q6,q0,q1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,high.w2,q2,q3,q0,j2,j6]
    ·rcases h.vCases with q0|⟨q0,j2,j8,j9,f0,j6⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,q6,q0,q1]
      ·rcases h.highCash64 high.toHigh53 with ⟨q9,f1⟩|q9|⟨q9,f1,f2,f4⟩|⟨q9,f1,f2,f4⟩
       ·linarith only[q4,q9]
       ·linarith only[h.q.hi,high.eq,q3,q6,j4,q0,q1,q9]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q2,q3,q6,q0,f1,f2]
       ·rcases step53 a (2) with q7|q7
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q2,q3,q6,q0,q1,q7]
        ·rcases step53 p (378) with q8|q8
         ·rcases step53 e (0) with j0|j0
          ·linarith only[h.q.hi,q6,q0,j0]
          ·rcases step53 k (106) with j3|j3
           ·linarith only[h.q.he.2,high.w5,q2,q3,q6,q0,q1,j3]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q3,q0,q1,j0,j3]
         ·rcases step53 e (0) with j0|j0
          ·linarith only[h.q.hi,q6,q0,j0]
          ·rcases step53 k (106) with j3|j3
           ·linarith only[h.q.he.2,high.w5,q2,q3,q6,q0,q1,j3]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q3,q0,q1,j0,j3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q0,j2]
    ·rcases h.vCases with q0|⟨q0,j2,j8,j9,f0,j6⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q6,q1]
      ·rcases splitGap53 h.q.hp (by decide) (43) with q9|q9
       ·rcases step53 k (106) with q7|q7
        ·rcases step53 r (86) with q8|q8
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.eq,q2,q3,q0,q1,q8]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
          ·linarith only[ay,high.eq,q2,q3,q7,q8,j0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.w5,q2,q3,q0,q9,q8,j0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,lm,high.eq,q3,q6,q0,q1,q9,q7]
       ·rcases step53 k (106) with q7|q7
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q3,q9,q7]
        ·rcases step53 w (173) with q8|q8
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q3,q0,q9,q7,q8]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q3,q0,q7,q8]
     ·linarith only[ie,high.w2,q6,q0,j2]
    ·rcases h.vCases with q0|⟨q0,j2,j8,j9,f0,j6⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q6,q1]
      ·rcases splitGap53 h.q.hp (by decide) (43) with q9|q9
       ·rcases step53 k (106) with q7|q7
        ·rcases step53 r (86) with q8|q8
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.eq,q2,q3,q0,q1,q8]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
          ·linarith only[ay,high.eq,q2,q3,q7,q8,j0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.w5,q2,q3,q0,q9,q8,j0]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,lm,high.eq,q3,q6,q0,q1,q9,q7]
       ·rcases step53 k (106) with q7|q7
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q3,q9,q7]
        ·rcases step53 w (173) with q8|q8
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q3,q0,q9,q7,q8]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q3,q0,q7,q8]
     ·linarith only[ie,high.w2,q6,q0,j2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,q3,q5]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,q3,q5]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,q5]
