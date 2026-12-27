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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j1,j9⟩|⟨q1,j0,j1,j9⟩|⟨q1,j0,j1,j9⟩|⟨q1,j0,j1,j9⟩|⟨q1,j0,j1,j9⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,yn,ay,ez,ezr,erz,az,q2,q1]
   ·rcases step53 k (-1) with q3|q3
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.pay.pole.1,un,yn,ez,ezr,q2,q3]
    ·rcases step53 r (0) with q5|q5
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,un,yn,ezr,q2,q3,q5]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ez,erz,q2,q5,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,erz,j0,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,j0,j1,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[h.q.he.2,q2,j0,j1,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q3,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,j0,j1,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[h.q.he.2,q2,j0,j1,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q3,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,j0,j1,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[h.q.he.2,q2,j0,j1,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q3,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,j0,j1,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[h.q.he.2,q2,j0,j1,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q3,q0]
   ·rcases step53 k (0) with q3|q3
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,q2,j0,j1,q3]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·linarith only[h.q.he.2,q2,j0,j1,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q2,q5,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,erz,q3,q0]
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
  rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j0,j1,j9,f9,g0⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q3,j2⟩|⟨q3,j2,j8,f0⟩|⟨q3,j2,j8,f0⟩|⟨q3,j2,j8,f0,f6⟩|⟨q3,j2,j8,f0,f6⟩
    ·linarith only[h.bi,h.so,av,yn,cm,hg,ie,lm,la,high.eq,q2,q1,q3]
    ·rcases step53 k (170) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q2,q0]
      ·linarith only[h.q.he.2,h.q.ha,q2,j2,q5,q0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,q2,q5,q0]
      ·rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
       ·rcases step53 r (170) with q8|q8
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j2,q8]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,high.eq,q2,q1,j2,j8,q0,q4,q8]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q2,q4]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q2,q4]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q2,q4]
    ·rcases step53 k (170) with q5|q5
     ·rcases step53 w (341) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,j8,q5,q0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,j2,q5,q0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith only[h.q.he.2,h.q.hi,hg,high.eq,q2,q1,j8,q5,q0]
      ·rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
       ·rcases step53 p (826) with q8|q8
        ·rcases step53 k (213) with q7|q7
         ·linarith only[h.q.he.2,lm,high.eq,q1,j2,q0,q4,q7]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,q2,q1,f0,q4,q8,q7]
        ·rcases step53 k (213) with q7|q7
         ·linarith only[h.q.he.2,lm,high.eq,q1,j2,q0,q4,q7]
         ·rcases step53 p (836) with q9|q9
          ·rcases step53 w (341) with q6|q6
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,yn,hg,high.eq,q1,q7,q6]
           ·linarith only[h.q.he.2,lm,high.eq,q2,q1,j2,q4,q6]
          ·rcases step53 w (341) with q6|q6
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,yn,hg,high.eq,q1,q7,q6]
           ·linarith only[h.q.he.2,lm,high.eq,q2,q1,j2,q4,q6]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q2,q4]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q2,q4]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q2,q4]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q2,j2]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q2,j2]
   ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q2,q1,j0]
  ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (102) with q5|q5
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,yn,hg,la,high.eq,q3,q5]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ay,high.eq,q1,q3,q5]
    ·rcases h.mains60 high.toHigh53 with ⟨q5,j3⟩|⟨q5,j3,j4,j6⟩|⟨q5,j3,j4,j6⟩|⟨q5,j3,j4,j6,f7⟩|⟨q5,j3,j4,j6,f7⟩
     ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.bi,uv,ay,ie,high.eq,high.w2,high.w5,q1,q3,q5]
     ·rcases h.vCases with q0|⟨q0,j7,f2,f3,f4,f1⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q2,q1,q3,j3,q0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,q2,q1,q3,q0,j7,f1]
     ·rcases h.vCases with q0|⟨q0,j7,f2,f3,f4,f1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q4,j5⟩|q4|⟨q4,j5,f5,f8⟩|⟨q4,j5,f5,f8⟩
       ·linarith only[q5,q4]
       ·linarith only[h.q.hi,high.eq,q2,q1,j3,j4,q0,q4]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q2,q1,q3,j3,q0,f5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q2,q1,q3,j3,q0,q8]
        ·rcases step53 k (213) with q7|q7
         ·linarith only[h.q.he.2,high.w5,q2,q1,q3,j3,q0,q7]
         ·rcases splitGap53 h.q.hp (by decide) (86) with q9|q9
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,high.eq,high.w5,q1,q0,q8,q7,q9]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,j3,q0,q7,q9]
      ·linarith only[h.q.hi,high.eq,high.w2,q2,q1,j4,q0,j7]
     ·rcases h.vCases with q0|⟨q0,j7,f2,f3,f4,f1⟩
      ·rcases step53 k (213) with q4|q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
        ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q2,q1,q3,q4,q8]
        ·rcases step53 r (172) with q7|q7
         ·linarith only[h.q.hv.1,ya,hg,ie,lm,q2,q8,q7]
         ·rcases step53 p (1652) with q9|q9
          ·rcases step53 e (0) with q6|q6
           ·linarith only[h.q.hv.1,ie,high.w5,q1,q3,q4,q7,q6]
           ·rcases step53 k (212) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q3,q7,d10x0]
            ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,j6,q0,q9,q6,d10x0]
          ·rcases step53 e (0) with q6|q6
           ·linarith only[h.q.hv.1,ie,high.w5,q1,q3,q4,q7,q6]
           ·rcases step53 k (212) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q3,d10x0]
            ·rcases step53 w (344) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,hg,j4,q0,q8,q7,q6,d10x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,j4,q0,q6,d10x0,d11x0]
       ·rcases step53 w (342) with q8|q8
        ·linarith only[h.q.he.1,hg,high.eq,q2,j3,q8]
        ·rcases step53 p (1691) with q7|q7
         ·rcases step53 a (3) with q9|q9
          ·linarith only[h.q.hv.1,ie,lm,high.eq,q2,q1,q8,q9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
           ·linarith only[ay,q9,q6]
           ·rcases splitGap53 h.q.hp (by decide) (86) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ie,high.eq,high.w5,q1,j6,q4,q7,q9,d10x0]
            ·rcases step53 w (344) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q1,q0,q4,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q0,q4,d11x0]
         ·rcases step53 r (172) with q9|q9
          ·linarith only[h.q.hv.1,ie,lm,high.eq,q2,q1,q8,q9]
          ·rcases splitGap53 h.q.hp (by decide) (86) with q6|q6
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,j4,q0,q4,q9,q6]
           ·rcases step53 w (344) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q1,q0,q4,q6,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q0,q4,d10x0]
      ·linarith only[ie,high.w2,j3,q0,j7]
     ·rcases h.vCases with q0|⟨q0,j7,f2,f3,f4,f1⟩
      ·rcases step53 k (213) with q4|q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
        ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q2,q1,q3,q4,q8]
        ·rcases step53 r (172) with q7|q7
         ·linarith only[h.q.hv.1,ya,hg,ie,lm,q2,q8,q7]
         ·rcases step53 p (1652) with q9|q9
          ·rcases step53 e (0) with q6|q6
           ·linarith only[h.q.hv.1,ie,high.w5,q1,q3,q4,q7,q6]
           ·rcases step53 k (212) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q3,q7,d10x0]
            ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,j6,q0,q9,q6,d10x0]
          ·rcases step53 e (0) with q6|q6
           ·linarith only[h.q.hv.1,ie,high.w5,q1,q3,q4,q7,q6]
           ·rcases step53 k (212) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,q3,d10x0]
            ·rcases step53 w (344) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,hg,j4,q0,q8,q7,q6,d10x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,j4,q0,q6,d10x0,d11x0]
       ·rcases step53 w (342) with q8|q8
        ·linarith only[h.q.he.1,hg,high.eq,q2,j3,q8]
        ·rcases step53 p (1691) with q7|q7
         ·rcases step53 a (3) with q9|q9
          ·linarith only[h.q.hv.1,ie,lm,high.eq,q2,q1,q8,q9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
           ·linarith only[ay,q9,q6]
           ·rcases splitGap53 h.q.hp (by decide) (86) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ie,high.eq,high.w5,q1,j6,q4,q7,q9,d10x0]
            ·rcases step53 w (344) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q1,q0,q4,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q0,q4,d11x0]
         ·rcases step53 r (172) with q9|q9
          ·linarith only[h.q.hv.1,ie,lm,high.eq,q2,q1,q8,q9]
          ·rcases splitGap53 h.q.hp (by decide) (86) with q6|q6
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,j4,q0,q4,q9,q6]
           ·rcases step53 w (344) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q1,q0,q4,q6,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q0,q4,d10x0]
      ·linarith only[ie,high.w2,j3,q0,j7]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,q1,j0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,q1,j0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,j0]
