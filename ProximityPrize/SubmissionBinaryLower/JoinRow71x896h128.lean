import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x896h128:EvenRules53 128 ⟨3860824311,826056153,-932453802,538075988,360058634,-898118622,-517763914,160536862,137409205,2117315968,0,300000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j6:=h.pay.pole.1;have f1:=h.q.he.2;have f2:=h.q.hv.1;have f4:=h.q.hc;have g3:=h.bi;have g5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,q7,j1⟩|⟨q3,q4,q7,j1⟩|⟨q3,q4,q7,j1⟩|⟨q3,q4,q7,j1⟩|⟨q3,q4,q7,j1⟩
   ·linarith only[f4,f2,g3,g5,yn,ay,ez,ezr,erz,az,q1,q3]
   ·rcases step53 k (-1) with q0|q0
    ·linarith only[f4,h.q.he.1,f2,g5,j6,re,ut,yn,ez,q1,q0]
    ·rcases step53 r (0) with q2|q2
     ·linarith only[f4,h.q.hi,g3,j6,re,un,yn,ezr,q1,q0,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
      ·linarith only[f4,f2,g3,j6,ut,ay,ez,erz,q1,q4,q2,q5]
      ·linarith only[f4,f2,g3,g5,j6,ut,ay,ez,erz,q1,q4,q5]
   ·rcases step53 w (1) with q0|q0
    ·linarith only[f4,f1,f2,g3,j6,ut,ay,erz,q1,q4,q7,q0]
    ·linarith only[f4,f1,f2,g3,g5,j6,ut,ay,ez,erz,az,q0]
   ·rcases step53 w (1) with q0|q0
    ·linarith only[f4,f1,f2,g3,j6,ut,ay,erz,q1,q4,q7,q0]
    ·linarith only[f4,f1,f2,g3,g5,j6,ut,ay,ez,erz,az,q0]
   ·rcases step53 w (1) with q0|q0
    ·linarith only[f4,f1,f2,g3,j6,ut,ay,erz,q1,q4,q7,q0]
    ·linarith only[f4,f1,f2,g3,g5,j6,ut,ay,ez,erz,az,q0]
   ·rcases step53 w (1) with q0|q0
    ·linarith only[f4,f1,f2,g3,j6,ut,ay,erz,q1,q4,q7,q0]
    ·linarith only[f4,f1,f2,g3,g5,j6,ut,ay,ez,erz,az,q0]
   ·rcases step53 w (1) with q0|q0
    ·linarith only[f4,f1,f2,g3,j6,ut,ay,erz,q1,q4,q7,q0]
    ·linarith only[f4,f1,f2,g3,g5,j6,ut,ay,ez,erz,az,q0]
  ·linarith only[f4,h.q.he.1,f2,h.q.hv.2,g3,un,ut,yn,ay,erz,az,q1]
  ·linarith only[f4,f1,f2,g3,g5,un,ut,yn,ez,kwz,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,un,ut,yn,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j6:=h.pay.pole.1;have f0:=h.q.he.1;have f2:=h.q.hv.1;have f3:=h.q.hv.2;have f4:=h.q.hc;have f6:=h.q.hi;have g3:=h.bi;have g5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
  ·rcases step53 r (102) with q3|q3
   ·linarith only[f2,h.q.ha,g5,un,ut,yn,cm,hg,ie,la,high.eq,q1,q3]
   ·rcases splitGap53 h.q.hp (by decide) (51) with q0|q0
    ·linarith only[f6,f2,g3,g5,un,ut,yn,ay,cm,high.eq,q1,q3,q0]
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·rcases step53 w (154) with q5|q5
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·rcases step53 k (76) with q9|q9
        ·rcases splitMultiple53 hb0 (by decide) (1) with j0|j0
         ·linarith only[f4,h.q.he.2,f2,g5,un,ut,yn,hg,ie,la,hw,high.eq,j0]
         ·linarith only[f0,q0,q5,q9,j0]
        ·rcases splitMultiple53 hb0 (by decide) (1) with j0|j0
         ·linarith only[hw,q9,j0]
         ·linarith only[f4,f0,f6,g3,un,ut,ay,ie,high.eq,q0,q2,q8,j0]
       ·rcases splitMultiple53 hb0 (by decide) (1) with q9|q9
        ·linarith only[f2,f3,h.b0,g5,ya,hg,hw,high.eq,q8,q9]
        ·linarith only[f4,f0,f6,g3,un,ut,hg,ie,q0,q5,q8,q9]
      ·rcases step53 k (77) with q8|q8
       ·linarith only[f4,f2,g3,g5,un,ut,ay,ie,high.eq,q0,q2,q5,q8]
       ·linarith only[f4,f0,f6,g3,un,ut,ay,ie,high.eq,q1,q2,q5,q8]
     ·linarith only[h.q.he.2,f2,g5,un,ut,yn,ie,la,hw,high.eq,q1,q2,j2]
     ·linarith only[f2,f3,h.q.ha,h.b0,g5,hw,high.eq,q1,q2]
     ·linarith only[f2,f3,h.q.ha,h.b0,g5,hw,high.eq,q1,q2]
  ·rcases h.bucket hg with q3|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q0,q6⟩|⟨q0,q6,j3,j4⟩|⟨q0,q6,j3,j4⟩|⟨q0,q6,j3,j4,j5⟩|⟨q0,q6,j3,j4,j5⟩
    ·linarith only[f4,f0,f6,g3,av,yn,ay,ie,lm,high.eq,q1,q3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
     ·linarith only[f4,f2,f3,g3,j6,ut,yn,hg,ie,high.w2,q1,q2]
     ·linarith only[f4,f0,f6,g3,j6,ut,yn,ie,high.eq,q1,q3,q6,q2]
    ·linarith only[f4,f6,g3,j6,ut,ay,ie,high.eq,high.w2,high.w5,q1,q3,q6]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[f2,ay,ie,lm,high.eq,q6,q2]
     ·rcases splitGap53 h.q.hp (by decide) (43) with q5|q5
      ·linarith only[f4,g3,j6,ut,ya,ie,lm,high.eq,q1,q3,q6,q2,q5]
      ·linarith only[f4,f0,f6,g3,j6,ut,ay,ie,high.eq,high.w5,q1,q3,q5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[f2,ay,ie,lm,high.eq,q6,q2]
     ·rcases splitGap53 h.q.hp (by decide) (43) with q5|q5
      ·linarith only[f4,g3,j6,ut,ya,ie,lm,high.eq,q1,q3,q6,q2,q5]
      ·linarith only[f4,f0,f6,g3,j6,ut,ay,ie,high.eq,high.w5,q1,q3,q5]
   ·linarith only[f0,f6,f2,g3,g5,un,ut,yn,lm,high.eq,high.w2,q3,q4]
   ·linarith only[f0,f6,f2,g3,g5,un,ut,yn,lm,high.eq,high.w2,q3,q4]
   ·linarith only[f0,f6,f2,g3,g5,un,ut,yn,cm,lm,high.eq,high.w2,q4]
