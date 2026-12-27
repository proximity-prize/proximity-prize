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
  have g9:=h.pay.pole.1;have y4:=h.q.he.2;have y6:=h.q.hv.2;have y7:=h.q.hc;have y9:=h.q.hi;have o5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q5|⟨q5,j0,j5,f4,g0,f5⟩
   ·rcases step53 k (0) with q3|q3
    ·linarith only[y7,y9,h.q.hv.1,h.q.hr,o5,h.so,re,ut,uk,yn,hg,q3]
    ·linarith only[y7,y4,y9,o5,h.so,ut,av,yn,ay,hg,hw,q5,q3]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
    ·rcases step53 w (-1) with q0|q0
     ·rcases step53 k (1) with q2|q2
      ·linarith only[y7,y4,y9,o5,g9,yn,hg,q5,j5,f4,f5,q2]
      ·linarith only[y7,y4,y9,o5,g9,yn,hg,q5,j5,f5,q0,q2]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
      ·linarith only[y4,f4,q3,q0,q2]
      ·linarith only[y7,y9,o5,h.so,g9,yn,hg,ie,q1,q5,f5,q2]
    ·linarith only[y6,hw,q1,q5,q3]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
   ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
    ·linarith only[y7,y4,y9,o5,ut,av,yn,ay,hg,ie,q1,q5,q3]
    ·linarith only[y7,y4,y9,y6,o5,ut,av,yn,ay,hg,hw,q5,q3]
   ·rcases step53 k (3) with q3|q3
    ·rcases h.vCases with q0|⟨q0,q9,j6,j7,f8,g1⟩
     ·linarith only[y7,y4,y9,o5,h.so,ut,av,yn,ay,hg,hw,q1,q0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith only[y7,y4,y9,o5,g9,yn,hg,q1,q0,j7,g1,q2]
      ·linarith only[y6,hw,q3,q0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith only[y7,y4,y9,o5,ut,av,yn,ay,hg,ie,q3,q0,q2]
      ·linarith only[y7,y4,y9,y6,o5,ut,av,yn,ay,hg,hw,q0,q2]
     ·rcases step53 k (4) with q2|q2
      ·rcases h.vCases with q4|⟨q4,j8,f2,f6,g6,g2⟩
       ·linarith only[y7,y4,y9,o5,h.so,ut,av,yn,ay,hg,hw,q3,q4]
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·linarith only[y7,y4,y9,o5,g9,yn,hg,q3,q4,f6,g2,q6]
        ·linarith only[y6,hw,q2,q4,q6]
      ·rcases splitGap53 h.q.hp (by decide) (2) with q4|q4
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·linarith only[y7,y4,y9,o5,ut,av,yn,ay,hg,ie,q2,q4,q6]
        ·linarith only[y7,y4,y9,y6,o5,ut,av,yn,ay,hg,hw,q4,q6]
       ·rcases step53 k (5) with q6|q6
        ·linarith only[y7,y4,y9,o5,h.so,ut,av,yn,ay,hg,hw,q4,q6]
        ·linarith only[y7,y4,y9,y6,o5,h.so,ut,av,yn,ay,hg,hw,q6]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q1|⟨q1,j2,g7,j9,g3,f0⟩
  ·rcases h.uCases with q5|⟨q5,j0,j5,f4,g0⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,yn,cm,hg,la,high.eq,q5,q3,q0]
     ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q4,j8⟩|q4|⟨q4,j8,f2,f6⟩|⟨q4,j8,f2,f6⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,ay,high.eq,q1,q5,q3,q0,q2,q4]
       ·rcases step53 k (38) with q6|q6
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,yn,hg,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,q1,q5,q0,q2,q4,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·linarith only[ay,j8,q6]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,q1,q5,q3,q0,q6]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ay,hg,high.eq,q5,q3,f2]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,yn,ie,la,hw,high.eq,q5,q3,q2,j1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
    ·rcases h.bucket hg with q0|⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q2,j1⟩|⟨q2,j1,j3,f3⟩|⟨q2,j1,j3,f3⟩|⟨q2,j1,j3,f3,g4⟩|⟨q2,j1,j3,f3,g4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q5,q2,q4]
       ·rcases h.cash67 with q6|⟨q6,g8⟩
        ·linarith only[q2,q6]
        ·rcases step53 k (53) with q8|q8
         ·linarith only[h.q.hc,h.bi,yn,ay,ie,lm,high.eq,q1,q5,q3,q0,q4,q8]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,yn,ay,lm,high.eq,q1,q5,q0,q4,q8]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
       ·rcases step53 k (53) with q6|q6
        ·rcases step53 a (0) with q8|q8
         ·rcases step53 r (42) with q7|q7
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j1,q7]
          ·linarith only[high.eq,q3,q0,q6,q8,q7]
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,yn,high.eq,q1,q5,q3,q0,j1,j3,q4,q8]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ya,hg,high.eq,q1,q5,j3,q4,q6]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,q1,q5,q3,q0,j1,j3,q4]
      ·rcases step53 k (53) with q4|q4
       ·linarith only[h.q.he.2,lm,high.eq,q1,q3,q0,j1,q4]
       ·rcases step53 r (43) with q6|q6
        ·rcases step53 p (189) with q8|q8
         ·rcases step53 a (0) with q7|q7
          ·linarith only[h.q.he.2,lm,high.eq,q1,q0,j1,f3,q4,q8,q7]
          ·linarith only[h.q.he.2,hg,lm,q1,j1,q6,q7]
         ·rcases step53 w (85) with q7|q7
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,yn,hg,high.eq,q1,q5,q4,q7]
          ·linarith only[h.q.he.2,lm,high.eq,q1,q0,j1,q6,q7]
        ·rcases h.highCash64 high.toHigh53 with ⟨q8,f7⟩|q8|⟨q8,f7,f9,g5⟩|⟨q8,f7,f9,g5⟩
         ·linarith only[q2,q8]
         ·linarith only[h.q.he.2,h.q.hi,high.eq,q1,q0,j3,q6,q8]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,q1,q5,q3,q0,j1,f7,f9]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
          ·linarith only[h.q.he.2,q6,q7]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,high.w5,q1,q5,q0,q4,q7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,j1,q4]
       ·rcases step53 k (53) with q6|q6
        ·rcases step53 e (0) with q8|q8
         ·linarith only[h.q.hv.1,ie,lm,high.eq,q3,q0,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q4,q7]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,high.eq,high.w5,q1,q5,q3,q0,j3,q8,q7]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,lm,high.eq,q1,q5,q0,j3,q4,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,j1,q4]
       ·rcases step53 k (53) with q6|q6
        ·rcases step53 e (0) with q8|q8
         ·linarith only[h.q.hv.1,ie,lm,high.eq,q3,q0,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q4,q7]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,high.eq,high.w5,q1,q5,q3,q0,j3,q8,q7]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ay,lm,high.eq,q1,q5,q0,j3,q4,q6]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,lm,la,high.eq,q1,q5,q0,q9]
     ·rcases step53 w (256) with q2|q2
      ·rcases splitGap53 h.q.hp (by decide) (63) with q4|q4
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q0,q4]
       ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,yn,lm,q1,q5,q0,q9,q2,q4]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ay,lm,high.eq,q1,q5,q0,q9,q2]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,lm,la,high.eq,q1,q5,q9]
   ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,j5,q3]
    ·rcases h.bucket hg with q0|⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9⟩
     ·rcases step53 k (43) with q2|q2
      ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,um,ay,hg,high.eq,q1,j0,j5,q4]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q2,q4]
      ·rcases h.fix with q4|⟨q4,j8,f2⟩
       ·linarith only[j0,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,q1,j0,j5,q0,q2,q8]
         ·rcases step53 k (53) with q7|q7
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q6,q8,q7]
          ·linarith only[h.q.hc,h.q.hi,h.bi,um,ay,lm,high.eq,q1,j0,q3,q0,q6,q7]
        ·rcases step53 r (45) with q8|q8
         ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
          ·linarith only[hg,high.eq,j5,q2,q8,q7]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,ya,lm,high.w5,q1,j0,q0,q6,q7]
         ·rcases splitGap53 h.q.hp (by decide) (22) with q7|q7
          ·linarith only[h.q.he.2,q8,q7]
          ·rcases step53 w (88) with j4|j4
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,q1,j0,q0,q2,q6,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,um,ay,high.eq,q1,j0,q0,q8,q7,d10x0,d11x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,q1,j0,q0,q2,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,um,hg,q1,j0,q8,q7,j4,d10x0,d11x0]
           ·rcases step53 k (44) with d10x0|d10x0
            ·rcases h.cash67 with d11x0|⟨d11x0,d11x1⟩
             ·linarith only[j0,d11x0]
             ·rcases step53 r (46) with d12x0|d12x0
              ·linarith only[h.q.hv.1,ie,high.w5,q0,q7,j4,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d13x0|d13x0
               ·linarith only[ay,high.eq,q0,j4,d12x0,d13x0]
               ·rcases step53 b (0) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,um,ay,high.eq,j0,q0,j4,d10x0,d14x0,d15x0]
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q7,d10x0,d15x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.bi,um,ay,high.eq,q1,j0,q0,q2,j4,d14x0,d15x0]
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q7,d10x0,d15x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,q0,q7,j4,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·rcases h.cash67 with d13x0|⟨d13x0,d13x1⟩
               ·linarith only[j0,d13x0]
               ·rcases step53 p (48) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.he.2,j4,d10x0,d12x0,d15x0]
                 ·linarith only[h.q.hc,h.bi,ya,ie,high.eq,high.w5,q1,q5,q0,d11x0,d12x0,d13x1,d14x0,d15x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.he.2,j4,d10x0,d12x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.2,h.bi,um,ya,high.eq,high.w5,q1,j0,q0,d11x0,d12x0,d15x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[ay,high.eq,q0,j4,d10x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,ay,high.eq,q1,j0,q0,d12x0,d13x0,d14x0]
               ·rcases step53 p (32) with d14x0|d14x0
                ·rcases h.cash67 with d15x0|⟨d15x0,d15x1⟩
                 ·linarith only[j0,d15x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,ay,high.eq,q1,q5,q0,d10x0,d14x0,d15x1,d16x0]
                  ·linarith only[h.q.hc,h.bi,h.pay.floor,ay,ie,high.eq,high.w5,q1,q5,q0,d12x0,d14x0,d15x1,d16x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,q1,j0,q0,j4,d10x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,ya,high.eq,high.w5,q1,j0,q0,d13x0,d15x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,um,ay,high.eq,high.w5,q1,j0,j5,q0,q9]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,um,ay,high.eq,high.w5,q1,j0,j5,q0,q9]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,um,ay,cm,high.eq,high.w5,q1,j0,j5,q9]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
   ·rcases step53 r (52) with q3|q3
    ·linarith only[hg,high.eq,j2,j9,q5,q3]
    ·rcases h.bucket hg with q0|⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9⟩
     ·rcases splitMultiple53 hb0 (by decide) (1) with q2|q2
      ·linarith only[hg,hw,high.eq,j2,j9,q2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,q1,j2,f0,q3,q0,q2]
     ·linarith only[hw,high.eq,j2,j9,q5,q0]
     ·linarith only[hw,high.eq,j2,j9,q5,q0]
     ·linarith only[hw,high.eq,j2,j9,q5,q0]
   ·rcases h.bucket hg with q3|⟨q3,f1⟩|⟨q3,f1⟩|⟨q3,f1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q0,q9⟩|⟨q0,q9,j6,j7⟩|⟨q0,q9,j6,j7⟩|⟨q0,q9,j6,j7,f8⟩|⟨q0,q9,j6,j7,f8⟩
     ·linarith only[g3,q0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q1,j2,q2]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,q1,j2,f0,q5,q3,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q1,j2,j6]
     ·linarith only[ie,high.w2,q1,j2,q9]
     ·linarith only[ie,high.w2,q1,j2,q9]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,q1,j2,f0,q3,f1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q1,j2,q3,q0]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,q1,j2,f0,q3,f1,q0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,q1,j2,f0,f1]
