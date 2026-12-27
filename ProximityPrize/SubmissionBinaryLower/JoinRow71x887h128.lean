import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x887h128:EvenRules53 128 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.pay.pole.1;have g7:=h.q.he.2;have y0:=h.q.hc;have y2:=h.q.hi;have y6:=h.oddLimit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with q0|⟨q0,j9,f6,f7,f8,f9⟩
  ·rcases step53 k (0) with q9|q9
   ·rcases splitMultiple53 hb0 (by decide) (0) with q8|q8
    ·linarith only[y0,h.q.hv.1,h.q.hr,h.bi,h.so,y6,re,un,ut,hg,q9,q8]
    ·linarith only[h.q.hv.1,h.q.hv.2,hw,q9,q8]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
    ·linarith only[y0,g7,y2,h.bi,y6,un,ut,hg,hw,q0,q9,q8]
    ·linarith only[y0,g7,y2,h.bi,h.so,y6,un,ut,hg,hw,q0,q8]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
   ·rcases step53 k (2) with q8|q8
    ·linarith only[y0,g7,y2,h.bi,g2,un,hg,q0,f6,f7,q9,q8]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
     ·linarith only[y0,g7,y2,h.bi,g2,un,hg,hw,q0,q9,q8,q7]
     ·linarith only[y0,y2,h.bi,h.so,g2,un,hg,ie,hw,q0,q9,q7]
   ·linarith only[ya,j9,q9]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.pay.pole.1;have g6:=h.q.he.1;have g7:=h.q.he.2;have g8:=h.q.hv.1;have g9:=h.q.hv.2;have y0:=h.q.hc;have y2:=h.q.hi;have y9:=h.bi;have o0:=h.b0;have o1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q0|⟨q0,j9,f6,f7,f8,f9⟩
  ·rcases splitGap53 h.q.hp (by decide) (42) with q9|q9
   ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
    ·linarith only[g7,g8,g9,h.q.ha,o0,o1,hg,high.eq,q9,q8]
    ·linarith only[g7,g8,g9,y9,un,ut,ya,cm,hg,lm,high.w2,q9,q8]
   ·rcases h.highCash64 high.toHigh53 with ⟨q8,j5⟩|q8|⟨q8,j5,j7,g0⟩|⟨q8,j5,j7,g0⟩
    ·linarith only[g6,y2,y9,o1,un,ya,cm,hg,lm,high.eq,q0,q9,q8]
    ·rcases h.bucket hg with q7|⟨q7,q3⟩|⟨q7,q3⟩|⟨q7,q3⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·rcases step53 k (85) with q1|q1
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·rcases step53 r (102) with q5|q5
         ·linarith only[y0,g8,h.q.ha,o1,un,ut,hg,ie,la,high.eq,q2,q4,q5]
         ·linarith only[y0,g7,y2,g8,y9,o1,un,ut,hg,q2,q4,q5]
        ·linarith only[g8,g9,ie,high.w5,q9,q7,q1,q4]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[y0,g7,y2,y9,un,ut,high.eq,q0,q8,q7,q2,q1,q4]
        ·linarith only[y0,g6,y2,y9,un,ut,high.eq,q0,q9,q8,q7,q2,q4]
      ·linarith only[ya,q8,q2]
     ·linarith only[y2,y9,o1,un,ut,ya,lm,la,high.eq,high.w2,q0,q7,q3]
     ·linarith only[y2,y9,o1,un,ut,ya,lm,la,high.eq,high.w2,q0,q7,q3]
     ·linarith only[y2,h.q.ha,y9,o1,un,ut,ya,cm,lm,la,high.eq,q0,q3]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
     ·linarith only[g7,y2,g8,y9,o1,g2,un,ya,cm,hg,high.eq,j5,q7]
     ·rcases h.bucket hg with q2|⟨q2,f4⟩|⟨q2,f4⟩|⟨q2,f4⟩
      ·linarith only[y0,g6,y9,g2,un,ya,ie,lm,high.eq,q0,j7,q7,q2]
      ·linarith only[g6,g8,y9,o1,g2,un,ya,ie,high.eq,j5,j7,q2,f4]
      ·linarith only[g6,g8,y9,o1,g2,un,ya,ie,high.eq,j5,j7,q2,f4]
      ·linarith only[g6,g8,y9,o1,g2,un,ya,cm,ie,high.eq,j5,j7,f4]
    ·rcases h.mains60 high.toHigh53 with ⟨q7,q3⟩|⟨q7,q3,f0,f1⟩|⟨q7,q3,f0,f1⟩|⟨q7,q3,f0,f1,g1⟩|⟨q7,q3,f0,f1,g1⟩
     ·linarith only[q8,q7]
     ·rcases step53 w (171) with q2|q2
      ·rcases step53 k (85) with q1|q1
       ·linarith only[g7,g8,o0,o1,hg,high.eq,q9,j7,q2,q1]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[g7,y2,o0,o1,hg,high.eq,j7,q2,q1,q4]
        ·linarith only[g7,y2,y9,g2,un,ya,cm,hg,high.eq,q0,j5,q2,q4]
      ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[y0,g7,y2,g8,y9,o1,g2,un,ya,hg,high.eq,j7,q4]
        ·linarith only[y0,y2,y9,g2,un,ya,high.eq,q0,q3,f0,q2,q1,q4]
       ·linarith only[y2,y9,o1,g2,un,ya,high.eq,q0,j5,q3,f0,q1,j1]
       ·linarith only[y2,y9,o1,g2,un,ya,high.eq,q0,j5,q3,f0,q1,j1]
       ·linarith only[y2,y9,o1,g2,un,ya,cm,high.eq,q0,j5,q3,f0,j1]
     ·rcases step53 a (2) with q2|q2
      ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[g7,y2,g8,o0,o1,hg,high.eq,j7,q2,q4]
        ·linarith only[y0,y2,y9,g2,un,ya,high.eq,q0,q9,q3,q2,q1,q4]
       ·linarith only[g7,y2,y9,o1,g2,un,ya,lm,high.eq,q0,j5,q1,j1]
       ·linarith only[g7,y2,y9,o1,g2,un,ya,lm,high.eq,q0,j5,q1,j1]
       ·linarith only[g7,y2,y9,o1,g2,un,ya,cm,lm,high.eq,q0,j5,j1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[g7,y2,g8,o0,o1,ay,hg,high.eq,j7,q1,q4]
        ·rcases h.bucket hg with q5|⟨q5,j8⟩|⟨q5,j8⟩|⟨q5,j8⟩
         ·linarith only[y0,y2,y9,g2,un,ay,lm,high.eq,q0,q3,q1,q4,q5]
         ·linarith only[g7,y2,y9,o1,g2,un,lm,high.eq,q0,q2,q1,q5,j8]
         ·linarith only[g7,y2,y9,o1,g2,un,lm,high.eq,q0,q2,q1,q5,j8]
         ·linarith only[y2,y9,o1,g2,un,cm,lm,high.eq,high.w5,q0,q2,q1,j8]
       ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
        ·linarith only[g7,ya,hg,lm,q0,q3,q1,q4]
        ·rcases h.bucket hg with q5|⟨q5,j8⟩|⟨q5,j8⟩|⟨q5,j8⟩
         ·rcases step53 w (173) with j6|j6
          ·rcases step53 k (86) with j0|j0
           ·rcases step53 b (0) with q6|q6
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j3|j3
             ·rcases splitMultiple53 hb0 (by decide) (2) with j2|j2
              ·linarith only[g7,y2,g8,o0,o1,ay,hg,high.eq,j7,j3,j2]
              ·linarith only[ie,lm,high.w5,q3,q2,q4,j6,j0,j2]
             ·rcases splitMultiple53 hb0 (by decide) (2) with j2|j2
              ·linarith only[g7,y2,g8,o0,o1,hg,high.eq,j7,j6,j2]
              ·linarith only[ie,lm,high.w5,q3,q2,q4,j6,j0,j2]
            ·linarith only[g7,y9,q0,q3,q6]
           ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
            ·linarith only[g7,y2,o0,o1,hg,high.eq,j7,j6,j0,q6]
            ·linarith only[y0,y2,y9,g2,un,ya,hg,high.eq,q0,q3,q4,j6,q6]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j0|j0
           ·rcases step53 k (86) with q6|q6
            ·linarith only[g7,g8,o0,o1,q3,j6,q6]
            ·rcases splitMultiple53 hb0 (by decide) (2) with j3|j3
             ·linarith only[g7,y2,o0,o1,ay,j7,j6,j0,q6,j3]
             ·linarith only[y0,y9,g2,un,high.w5,q0,q3,q4,q5,j6,j0,j3]
           ·rcases splitGap53 h.q.hp (by decide) (44) with q6|q6
            ·linarith only[g7,ya,hg,high.eq,high.w5,q0,q3,j0,q6]
            ·rcases step53 k (87) with j3|j3
             ·rcases step53 b (0) with j2|j2
              ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
               ·linarith only[g7,g8,g9,o0,o1,hg,high.eq,j7,j3,j4]
               ·linarith only[g8,g9,high.w5,q3,q5,q6,j3,j4]
              ·linarith only[g7,y9,q0,q3,j2]
             ·rcases splitGap53 h.q.hp (by decide) (45) with j2|j2
              ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
               ·linarith only[g7,j6,j3,j2,j4]
               ·linarith only[y0,y2,y9,g2,un,ya,high.eq,high.w5,q0,q3,q5,q6,j4]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with j4|j4
               ·rcases splitMultiple53 hb0 (by decide) (2) with f2|f2
                ·linarith only[g7,y2,o0,o1,ay,j7,j6,j3,j4,f2]
                ·linarith only[y0,y2,y9,g2,un,ay,high.eq,q0,q3,q5,j2,j4,f2]
               ·rcases step53 k (88) with f2|f2
                ·rcases step53 b (0) with f3|f3
                 ·rcases splitMultiple53 hb0 (by decide) (2) with f5|f5
                  ·linarith only[g7,g8,g9,o0,o1,hg,high.eq,j7,f2,f5]
                  ·linarith only[g8,g9,high.w5,q3,q5,j2,f2,f5]
                 ·linarith only[g7,y9,q0,q3,f3]
                ·rcases splitMultiple53 hb0 (by decide) (2) with f3|f3
                 ·linarith only[y0,g7,y2,g8,y9,o1,g2,un,ya,hg,high.eq,j7,f3]
                 ·linarith only[y0,y2,y9,g2,un,ya,high.eq,high.w5,q0,q3,q5,j4,f3]
         ·linarith only[y2,y9,o1,g2,un,ya,high.eq,high.w5,q0,q3,q1,q5,j8]
         ·linarith only[y2,y9,o1,g2,un,ya,high.eq,high.w5,q0,q3,q1,q5,j8]
         ·linarith only[y2,y9,o1,g2,un,ya,cm,high.eq,high.w5,q0,q3,q1,j8]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith only[g8,g9,o1,g2,un,ya,cm,hg,ie,hw,high.eq,q3,q2]
      ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
       ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
        ·linarith only[y0,y9,g2,un,ya,ie,lm,high.eq,high.w5,q0,q2,q1,q4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
         ·linarith only[y0,g6,y2,y9,g2,un,ay,high.eq,q0,q2,q1,q4,q5]
         ·rcases step53 p (809) with j6|j6
          ·rcases step53 r (88) with j0|j0
           ·linarith only[g8,ya,hg,ie,high.eq,high.w5,q4,q5,j0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with q6|q6
            ·linarith only[g8,ay,ie,high.eq,high.w5,f1,q2,q1,j6,j0,q6]
            ·linarith only[y0,y9,g2,un,ya,ie,high.eq,high.w5,q0,f1,q2,q1,j6,q6]
          ·rcases step53 w (173) with j0|j0
           ·linarith only[y0,y2,y9,g2,un,ya,hg,high.eq,q0,q3,q2,q5,j0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with q6|q6
            ·linarith only[y0,y9,g2,un,ya,ie,high.eq,high.w5,q0,q2,q1,j0,q6]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j3|j3
             ·linarith only[y0,g6,y9,g2,un,ie,high.w5,q0,q2,q1,q6,j3]
             ·rcases splitGap53 h.q.hp (by decide) (45) with j2|j2
              ·linarith only[y0,y9,g2,un,ya,ie,high.eq,high.w5,q0,q2,q1,j3,j2]
              ·rcases step53 k (107) with j4|j4
               ·linarith only[g8,g9,ie,high.w5,q2,q1,j2,j4]
               ·linarith only[y0,g6,y9,g2,un,ya,ie,high.eq,high.w5,q0,q2,q1,j4]
       ·linarith only[y2,y9,o1,g2,un,ya,lm,high.eq,q0,j5,q3,q1,j1]
       ·linarith only[y2,y9,o1,g2,un,ya,lm,high.eq,q0,j5,q3,q1,j1]
       ·linarith only[y2,y9,o1,g2,un,ya,cm,lm,high.eq,q0,j5,q3,j1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith only[g8,g9,o1,g2,un,ya,cm,hg,ie,hw,high.eq,q3,q2]
      ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
       ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
        ·linarith only[y0,y9,g2,un,ya,ie,lm,high.eq,high.w5,q0,q2,q1,q4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
         ·linarith only[y0,g6,y2,y9,g2,un,ay,high.eq,q0,q2,q1,q4,q5]
         ·rcases step53 p (809) with j6|j6
          ·rcases step53 r (88) with j0|j0
           ·linarith only[g8,ya,hg,ie,high.eq,high.w5,q4,q5,j0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with q6|q6
            ·linarith only[g8,ay,ie,high.eq,high.w5,f1,q2,q1,j6,j0,q6]
            ·linarith only[y0,y9,g2,un,ya,ie,high.eq,high.w5,q0,f1,q2,q1,j6,q6]
          ·rcases step53 w (173) with j0|j0
           ·linarith only[y0,y2,y9,g2,un,ya,hg,high.eq,q0,q3,q2,q5,j0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with q6|q6
            ·linarith only[y0,y9,g2,un,ya,ie,high.eq,high.w5,q0,q2,q1,j0,q6]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j3|j3
             ·linarith only[y0,g6,y9,g2,un,ie,high.w5,q0,q2,q1,q6,j3]
             ·rcases splitGap53 h.q.hp (by decide) (45) with j2|j2
              ·linarith only[y0,y9,g2,un,ya,ie,high.eq,high.w5,q0,q2,q1,j3,j2]
              ·rcases step53 k (107) with j4|j4
               ·linarith only[g8,g9,ie,high.w5,q2,q1,j2,j4]
               ·linarith only[y0,g6,y9,g2,un,ya,ie,high.eq,high.w5,q0,q2,q1,j4]
       ·linarith only[y2,y9,o1,g2,un,ya,lm,high.eq,q0,j5,q3,q1,j1]
       ·linarith only[y2,y9,o1,g2,un,ya,lm,high.eq,q0,j5,q3,q1,j1]
       ·linarith only[y2,y9,o1,g2,un,ya,cm,lm,high.eq,q0,j5,q3,j1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
   ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
    ·linarith only[g7,y2,y9,o1,g2,un,cm,hg,high.eq,q0,j9,q9,q8]
    ·rcases h.bucket hg with q7|⟨q7,q3⟩|⟨q7,q3⟩|⟨q7,q3⟩
     ·linarith only[y0,g7,y2,y9,g2,un,high.eq,high.w2,q0,j9,q9,q8,q7]
     ·linarith only[g7,y2,y9,o1,g2,un,high.eq,high.w2,q0,j9,q9,q7,q3]
     ·linarith only[g7,y2,y9,o1,g2,un,high.eq,high.w2,q0,j9,q9,q7,q3]
     ·linarith only[g7,y2,y9,o1,g2,un,cm,high.eq,high.w2,q0,j9,q9,q3]
   ·linarith only[ya,j9,q9]
