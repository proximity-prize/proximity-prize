import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x1045h64:EvenRules53 64 ⟨61962718944,19614952401,-29606339524,8499291166,6303900596,-6118975281,-8562011526,2258112930,2230349347,10,0,-3387169375,60333975,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,ut,uk,yn,erz,kz,kwz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y9:=h.pay.pole.1;have o4:=h.q.he.2;have o6:=h.q.hv.2;have o7:=h.q.hc;have o9:=h.q.hi;have t6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q5|⟨q5,j0,f0,g0,g8,g1⟩
   ·rcases step53 k (0) with q3|q3
    ·linarith only[o7,o9,h.q.hv.1,h.q.hr,t6,h.so,re,ut,uk,yn,hg,q3]
    ·linarith only[o7,o4,o9,t6,h.so,ut,av,yn,ay,hg,hw,q5,q3]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
    ·rcases step53 w (-1) with q0|q0
     ·rcases step53 k (1) with q2|q2
      ·linarith only[o7,o4,o9,t6,y9,yn,hg,q5,f0,g0,g1,q2]
      ·linarith only[o7,o4,o9,t6,y9,yn,hg,q5,f0,g1,q0,q2]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
      ·linarith only[o4,g0,q3,q0,q2]
      ·linarith only[o7,o9,t6,h.so,y9,yn,hg,ie,q1,q5,g1,q2]
    ·linarith only[o6,hw,q1,q5,q3]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
   ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
    ·linarith only[o7,o4,o9,t6,ut,av,yn,ay,hg,ie,q1,q5,q3]
    ·linarith only[o7,o4,o9,o6,t6,ut,av,yn,ay,hg,hw,q5,q3]
   ·rcases step53 k (3) with q3|q3
    ·rcases h.vCases with q0|⟨q0,q9,f2,f3,g5,g9⟩
     ·linarith only[o7,o4,o9,t6,h.so,ut,av,yn,ay,hg,hw,q1,q0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith only[o7,o4,o9,t6,y9,yn,hg,q1,q0,f3,g9,q2]
      ·linarith only[o6,hw,q3,q0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith only[o7,o4,o9,t6,ut,av,yn,ay,hg,ie,q3,q0,q2]
      ·linarith only[o7,o4,o9,o6,t6,ut,av,yn,ay,hg,hw,q0,q2]
     ·rcases step53 k (4) with q2|q2
      ·rcases h.vCases with q4|⟨q4,f4,f8,g2,y5,y0⟩
       ·linarith only[o7,o4,o9,t6,h.so,ut,av,yn,ay,hg,hw,q3,q4]
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·linarith only[o7,o4,o9,t6,y9,yn,hg,q3,q4,g2,y0,q6]
        ·linarith only[o6,hw,q2,q4,q6]
      ·rcases splitGap53 h.q.hp (by decide) (2) with q4|q4
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·linarith only[o7,o4,o9,t6,ut,av,yn,ay,hg,ie,q2,q4,q6]
        ·linarith only[o7,o4,o9,o6,t6,ut,av,yn,ay,hg,hw,q4,q6]
       ·rcases step53 k (5) with q6|q6
        ·linarith only[o7,o4,o9,t6,h.so,ut,av,yn,ay,hg,hw,q4,q6]
        ·linarith only[o7,o4,o9,o6,t6,h.so,ut,av,yn,ay,hg,hw,q6]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y9:=h.pay.pole.1;have o3:=h.q.he.1;have o4:=h.q.he.2;have o5:=h.q.hv.1;have o6:=h.q.hv.2;have o7:=h.q.hc;have o9:=h.q.hi;have t1:=h.q.ha;have t6:=h.bi;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q1|⟨q1,j3,y6,f5,y1,f6⟩
  ·rcases h.uCases with q5|⟨q5,j0,f0,g0,g8⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
     ·linarith only[o4,o5,t1,t6,y9,yn,cm,hg,la,high.eq,q5,q3,q0]
     ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q4,f4⟩|q4|⟨q4,f4,f8,g2⟩|⟨q4,f4,f8,g2⟩
       ·linarith only[o7,o3,o9,t6,t8,ay,high.eq,q1,q5,q3,q0,q2,q4]
       ·rcases step53 k (38) with q6|q6
        ·linarith only[o7,o3,o9,o5,t6,t8,y9,yn,hg,q5,q0,q6]
        ·linarith only[o7,o3,o9,t6,y9,yn,high.eq,q1,q5,q0,q2,q4,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·linarith only[ay,f4,q6]
        ·linarith only[o7,o4,o9,t6,t8,y9,hg,q1,q5,q3,q0,q6]
       ·linarith only[o7,o4,o9,o5,t6,t8,y9,ay,hg,high.eq,q5,q3,f8]
      ·linarith only[o5,o6,t8,y9,yn,ie,la,hw,high.eq,q5,q3,q2,j2]
      ·linarith only[o5,o6,t1,h.b0,t8,hw,high.eq,q3,q2]
      ·linarith only[o5,o6,t1,h.b0,t8,hw,high.eq,q3,q2]
    ·rcases h.bucket hg with q0|⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q2,j2⟩|⟨q2,j2,j7,f9⟩|⟨q2,j2,j7,f9⟩|⟨q2,j2,j7,f9,y2⟩|⟨q2,j2,j7,f9,y2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q5,q2,q4]
       ·rcases h.cash67 with q6|⟨q6,y7⟩
        ·linarith only[q2,q6]
        ·rcases step53 k (53) with q8|q8
         ·linarith only[o7,t6,yn,ay,ie,lm,high.eq,q1,q5,q3,q0,q4,q8]
         ·linarith only[o7,o4,o9,t6,yn,ay,lm,high.eq,q1,q5,q0,q4,q8]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
       ·rcases step53 k (53) with q6|q6
        ·rcases step53 a (0) with q8|q8
         ·rcases step53 r (42) with q7|q7
          ·linarith only[o5,o6,t1,hg,lm,high.eq,j2,q7]
          ·linarith only[high.eq,q3,q0,q6,q8,q7]
         ·linarith only[o7,t6,y9,yn,high.eq,q1,q5,q3,q0,j2,j7,q4,q8]
        ·linarith only[o7,o9,t6,y9,yn,ya,hg,high.eq,q1,q5,j7,q4,q6]
       ·linarith only[o7,o9,t6,y9,ay,high.eq,q1,q5,q3,q0,j2,j7,q4]
      ·rcases step53 k (53) with q4|q4
       ·linarith only[o4,lm,high.eq,q1,q3,q0,j2,q4]
       ·rcases step53 r (43) with q6|q6
        ·rcases step53 p (189) with q8|q8
         ·rcases step53 a (0) with q7|q7
          ·linarith only[o4,lm,high.eq,q1,q0,j2,f9,q4,q8,q7]
          ·linarith only[o4,hg,lm,q1,j2,q6,q7]
         ·rcases step53 w (85) with q7|q7
          ·linarith only[o7,o4,o9,t1,t6,y9,yn,hg,high.eq,q1,q5,q4,q7]
          ·linarith only[o4,lm,high.eq,q1,q0,j2,q6,q7]
        ·rcases h.highCash64 high.toHigh53 with ⟨q8,g3⟩|q8|⟨q8,g3,g6,y3⟩|⟨q8,g3,g6,y3⟩
         ·linarith only[q2,q8]
         ·linarith only[o4,o9,high.eq,q1,q0,j7,q6,q8]
         ·linarith only[o7,o9,t6,y9,ay,high.eq,q1,q5,q3,q0,j2,g3,g6]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
          ·linarith only[o4,q6,q7]
          ·linarith only[o7,o4,o9,t6,y9,ay,high.eq,high.w5,q1,q5,q0,q4,q7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith only[o5,ay,ie,lm,high.eq,j2,q4]
       ·rcases step53 k (53) with q6|q6
        ·rcases step53 e (0) with q8|q8
         ·linarith only[o5,ie,lm,high.eq,q3,q0,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
          ·linarith only[o4,o5,o6,ya,hg,lm,q4,q7]
          ·linarith only[o7,t6,y9,ay,high.eq,high.w5,q1,q5,q3,q0,j7,q8,q7]
        ·linarith only[o7,o9,t6,y9,ay,lm,high.eq,q1,q5,q0,j7,q4,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith only[o5,ay,ie,lm,high.eq,j2,q4]
       ·rcases step53 k (53) with q6|q6
        ·rcases step53 e (0) with q8|q8
         ·linarith only[o5,ie,lm,high.eq,q3,q0,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
          ·linarith only[o4,o5,o6,ya,hg,lm,q4,q7]
          ·linarith only[o7,t6,y9,ay,high.eq,high.w5,q1,q5,q3,q0,j7,q8,q7]
        ·linarith only[o7,o9,t6,y9,ay,lm,high.eq,q1,q5,q0,j7,q4,q6]
     ·linarith only[o4,o9,t6,t8,y9,yn,lm,la,high.eq,q1,q5,q0,q9]
     ·rcases step53 w (256) with q2|q2
      ·rcases splitGap53 h.q.hp (by decide) (63) with q4|q4
       ·linarith only[o4,o5,o6,t1,lm,q0,q4]
       ·linarith only[o9,t1,t6,t8,y9,yn,lm,q1,q5,q0,q9,q2,q4]
      ·linarith only[o4,o9,t6,t8,y9,ay,lm,high.eq,q1,q5,q0,q9,q2]
     ·linarith only[o4,o9,t6,t8,y9,yn,cm,lm,la,high.eq,q1,q5,q9]
   ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
    ·linarith only[o4,o5,o6,hg,lm,f0,q3]
    ·rcases h.bucket hg with q0|⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9⟩
     ·rcases step53 k (43) with q2|q2
      ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
       ·linarith only[o7,o4,o9,t6,t8,um,ay,hg,high.eq,q1,j0,f0,q4]
       ·linarith only[o5,o6,ie,high.w5,q3,q0,q2,q4]
      ·rcases h.fix with q4|⟨q4,f4,f8⟩
       ·linarith only[j0,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith only[o7,o4,o9,t6,um,ay,high.eq,q1,j0,f0,q0,q2,q8]
         ·rcases step53 k (53) with q7|q7
          ·linarith only[o5,ay,ie,lm,high.eq,q3,q0,q6,q8,q7]
          ·linarith only[o7,o9,t6,um,ay,lm,high.eq,q1,j0,q3,q0,q6,q7]
        ·rcases step53 r (45) with q8|q8
         ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
          ·linarith only[hg,high.eq,f0,q2,q8,q7]
          ·linarith only[o7,o3,o9,t6,um,ya,lm,high.w5,q1,j0,q0,q6,q7]
         ·rcases splitGap53 h.q.hp (by decide) (22) with q7|q7
          ·linarith only[o4,q8,q7]
          ·rcases step53 w (88) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j5|j5
            ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
             ·linarith only[o7,o4,o9,t6,um,ay,high.eq,q1,j0,q0,q2,q6,j4]
             ·linarith only[o7,o9,t6,um,ay,high.eq,q1,j0,q0,q8,q7,j5,j4]
            ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
             ·linarith only[o7,o4,o9,t6,um,ay,high.eq,q1,j0,q0,q2,j5,j4]
             ·linarith only[o7,o9,t6,um,hg,q1,j0,q8,q7,j8,j5,j4]
           ·rcases step53 k (44) with j5|j5
            ·rcases h.cash67 with j4|⟨j4,y8⟩
             ·linarith only[j0,j4]
             ·rcases step53 r (46) with j9|j9
              ·linarith only[o5,ie,high.w5,q0,q7,j8,j9]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with f1|f1
               ·linarith only[ay,high.eq,q0,j8,j9,f1]
               ·rcases step53 b (0) with j6|j6
                ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
                 ·linarith only[o7,o4,o5,t8,um,ay,high.eq,j0,q0,j8,j5,j6,j1]
                 ·linarith only[o5,o6,ie,high.w5,q0,q7,j5,j1]
                ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
                 ·linarith only[o7,o4,t6,um,ay,high.eq,q1,j0,q0,q2,j8,j6,j1]
                 ·linarith only[o5,o6,ie,high.w5,q0,q7,j5,j1]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j4|j4
             ·linarith only[o5,ay,ie,high.eq,high.w5,q0,q7,j8,j4]
             ·rcases splitGap53 h.q.hp (by decide) (23) with j9|j9
              ·rcases h.cash67 with f1|⟨f1,y4⟩
               ·linarith only[j0,f1]
               ·rcases step53 p (48) with j6|j6
                ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
                 ·linarith only[o4,j8,j5,j9,j1]
                 ·linarith only[o7,t6,ya,ie,high.eq,high.w5,q1,q5,q0,j4,j9,y4,j6,j1]
                ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
                 ·linarith only[o4,j8,j5,j9,j1]
                 ·linarith only[o7,o4,t6,um,ya,high.eq,high.w5,q1,j0,q0,j4,j9,j1]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with f1|f1
               ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
                ·linarith only[ay,high.eq,q0,j8,j5,f1,j6]
                ·linarith only[o7,o3,o9,t6,um,ay,high.eq,q1,j0,q0,j9,f1,j6]
               ·rcases step53 p (32) with j6|j6
                ·rcases h.cash67 with j1|⟨j1,g7⟩
                 ·linarith only[j0,j1]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with g4|g4
                  ·linarith only[o7,o4,o9,t6,t8,ay,high.eq,q1,q5,q0,j5,j6,g7,g4]
                  ·linarith only[o7,t6,h.pay.floor,ay,ie,high.eq,high.w5,q1,q5,q0,j9,j6,g7,g4]
                ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
                 ·linarith only[o7,o4,o9,t6,um,ay,high.eq,q1,j0,q0,j8,j5,j1]
                 ·linarith only[o7,o3,o9,t6,um,ya,high.eq,high.w5,q1,j0,q0,f1,j1]
     ·linarith only[o4,o9,t6,t8,um,ay,high.eq,high.w5,q1,j0,f0,q0,q9]
     ·linarith only[o4,o9,t6,t8,um,ay,high.eq,high.w5,q1,j0,f0,q0,q9]
     ·linarith only[o4,o9,t6,t8,um,ay,cm,high.eq,high.w5,q1,j0,f0,q9]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
   ·rcases step53 r (52) with q3|q3
    ·linarith only[hg,high.eq,j3,f5,q5,q3]
    ·rcases h.bucket hg with q0|⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9⟩
     ·rcases splitMultiple53 hb0 (by decide) (1) with q2|q2
      ·linarith only[hg,hw,high.eq,j3,f5,q2]
      ·linarith only[o7,o4,o9,t6,y9,yn,high.eq,q1,j3,f6,q3,q0,q2]
     ·linarith only[hw,high.eq,j3,f5,q5,q0]
     ·linarith only[hw,high.eq,j3,f5,q5,q0]
     ·linarith only[hw,high.eq,j3,f5,q5,q0]
   ·rcases h.bucket hg with q3|⟨q3,f7⟩|⟨q3,f7⟩|⟨q3,f7⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q0,q9⟩|⟨q0,q9,f2,f3⟩|⟨q0,q9,f2,f3⟩|⟨q0,q9,f2,f3,g5⟩|⟨q0,q9,f2,f3,g5⟩
     ·linarith only[y1,q0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·linarith only[o4,o6,hg,high.eq,high.w2,q1,j3,q2]
      ·linarith only[o7,o9,t6,y9,yn,ie,high.eq,q1,j3,f6,q5,q3,q2]
     ·linarith only[o4,o9,high.w2,q1,j3,f2]
     ·linarith only[ie,high.w2,q1,j3,q9]
     ·linarith only[ie,high.w2,q1,j3,q9]
    ·linarith only[o4,o9,t6,t8,y9,yn,high.eq,high.w2,q1,j3,f6,q3,f7]
    ·rcases splitGap53 h.q.hp (by decide) (64) with q0|q0
     ·linarith only[o4,o6,high.eq,high.w2,q1,j3,q3,q0]
     ·linarith only[o9,t6,t8,y9,yn,ie,high.eq,q1,j3,f6,q3,f7,q0]
    ·linarith only[o4,o9,t6,t8,y9,yn,cm,high.eq,high.w2,q1,j3,f6,f7]
