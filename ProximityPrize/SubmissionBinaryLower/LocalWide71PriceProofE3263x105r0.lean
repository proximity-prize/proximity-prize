import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalWide71PriceProofE3263x105r0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem wide71PriceProofE3263x105r0:EvenRules53 32 ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have w6:=h.bi;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[t5,t4,w6,w8,t0,uv,av,uk,ay,ez,q3,q1,q0]
    ·linarith only[t5,t3,t4,h.q.hr,w6,w8,t0,re,un,yn,q3,q0]
   ·rcases step53 k (-1) with q0|q0
    ·linarith only[t5,t3,t4,h.q.hr,w8,t0,o7,ut,yn,ez,q3,q0]
    ·rcases h.vCases with q5|⟨q5,j9,f1,f2,g8,y5⟩
     ·rcases step53 r (0) with q2|q2
      ·linarith only[t5,h.q.hi,w6,t0,o7,re,ut,yn,q3,q0,q5,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith only[t5,w6,t0,o7,ut,ay,ez,erz,q3,j2,q5,q2,q4]
       ·linarith only[t5,w6,w8,t0,o7,ut,ay,ez,q3,j2,q0,q5,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      linarith only[t5,h.q.hi,w6,t0,o7,yn,q3,j2,q5,j9,y5,ve,vr]
   ·linarith only[t5,t3,t4,w6,w8,t0,o7,ut,ay,ez,q3,j2,j7]
   ·linarith only[t5,t3,t4,w6,w8,t0,o7,ut,ay,ez,q3,j2,j7]
   ·linarith only[t5,t3,t4,w6,w8,t0,o7,ut,ay,ez,q3,j2,j7]
   ·linarith only[t5,t3,t4,w6,w8,t0,o7,ut,ay,ez,q3,j2,j7]
   ·linarith only[t5,t3,t4,w6,w8,t0,o7,ut,ay,ez,q3,j2,j7]
  ·linarith only[t5,h.q.he.1,t4,w6,o7,h.pay.floor,ut,ay,rb,erz,az,hz.hw,q3]
  ·linarith only[t5,t3,t4,w6,w8,t0,o7,ut,yn,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t2:=h.q.he.2;have t4:=h.q.hv.2;have t5:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
  ·rcases step53 w (1) with q1|q1
   ·rcases h.vCases with q0|⟨q0,j1,f6,g2,y1,g9⟩
    ·rcases step53 k (-1) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q2|q2
      ·linarith only[t5,t2,t4,h.q.hK,h.bi,h.so,t0,o7,uk,yn,hg,q0,q2]
      ·linarith only[h.q.hv.1,h.q.hs,re,ie,q1,q5,q2]
     ·rcases step53 b (0) with q2|q2
      ·linarith only[t5,h.q.hi,h.so,t0,o7,re,ue,yn,hg,hw,q0,q5,q2]
      ·linarith only[t5,h.bi,t0,re,un,ut,yn,hg,ie,q1,q0,q5,q2]
    ·rcases step53 w (-1) with q5|q5
     ·linarith only[t5,t2,t4,h.bi,h.so,t0,o7,yn,hg,q0,f6,g9,q5]
     ·linarith only[t5,t2,t4,h.bi,h.so,t0,o7,yn,hg,q3,q0,g9,q5]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·linarith only[t2,h.q.hv.1,t4,h.b0,h.so,q3,q1,q0]
    ·linarith only[t5,h.q.hv.1,t4,h.bi,h.so,t0,o7,ut,yn,hg,ie,q3,q0]
  ·linarith only[t5,t2,h.q.hi,t4,h.bi,h.so,t0,o7,av,yn,ay,hg,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t7:=h.q.hi;have t9:=h.q.ha;have w6:=h.bi;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q3,j5⟩|⟨q3,j5,f9,f8⟩|⟨q3,j5,f9,f8⟩|⟨q3,j5,f9,f8,y8⟩|⟨q3,j5,f9,f8,y8⟩
  ·rcases h.uCases with q1|⟨q1,j2,j7,f5,y2⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q3,q1,q0]
    ·rcases step53 r (21) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith only[t3,t4,t9,w7,w8,hg,high.eq,q5,q2]
      ·linarith only[t2,t3,t4,t9,w6,un,yn,cm,hg,high.w2,j5,q0,q5,q2]
     ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
      ·rcases h.vCases with q4|⟨q4,f3,g0,g1,g3,g6⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q6|q6
        ·linarith only[t2,q5,q6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·rcases step53 k (21) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
           ·linarith only[t5,t3,t4,w6,w8,t0,un,yn,hg,ie,la,high.eq,q0,j0]
           ·linarith only[t3,t4,ie,high.w5,q2,q6,q8,j0]
          ·rcases step53 r (22) with j0|j0
           ·rcases splitMultiple53 hb0 (by decide) (2) with j3|j3
            ·linarith only[t9,hg,high.eq,q8,j0,j3]
            ·linarith only[t5,w6,un,ay,ie,lm,high.eq,j5,q0,q2,q4,q6,j0,j3]
           ·rcases splitMultiple53 hb0 (by decide) (2) with j3|j3
            ·linarith only[t5,t2,t7,w6,un,ay,high.eq,j5,q0,q2,q4,q7,q8,j3]
            ·linarith only[t5,t2,w6,un,ay,high.eq,high.w5,j5,q0,q2,q4,q7,j0,j3]
         ·rcases step53 k (21) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
           ·rcases splitMultiple53 hb0 (by decide) (2) with j3|j3
            ·linarith only[t2,t3,t4,w7,w8,ya,hg,high.eq,q7,j0,j3]
            ·linarith only[t3,t4,ie,high.w5,q2,q6,q8,j3]
           ·rcases splitMultiple53 hb0 (by decide) (2) with j3|j3
            ·linarith only[t5,t2,t3,t4,w6,w8,t0,un,ya,hg,high.eq,q0,q7,j3]
            ·linarith only[t3,t4,ie,high.w5,q2,q8,j0,j3]
          ·rcases h.cash67 with j0|⟨j0,g7⟩
           ·linarith only[q3,j0]
           ·rcases step53 r (23) with j3|j3
            ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
             ·linarith only[ya,hg,high.eq,q7,q8,j3,j6]
             ·linarith only[t5,t4,w6,un,ya,ie,lm,high.w5,q0,q2,q4,q7,g7,j6]
            ·rcases splitGap53 h.q.hp (by decide) (11) with j6|j6
             ·linarith only[t2,j3,j6]
             ·rcases step53 w (46) with j8|j8
              ·rcases splitMultiple53 hb0 (by decide) (2) with f4|f4
               ·linarith only[t5,t2,t7,w6,w8,un,ay,high.eq,q0,q2,q4,q8,g7,f4]
               ·linarith only[t5,w6,un,ay,ie,high.eq,high.w5,q0,q2,q4,g7,j6,j8,f4]
              ·rcases step53 k (22) with f4|f4
               ·rcases step53 r (25) with g4|g4
                ·linarith only[t3,t4,ie,high.w5,q2,j8,g4]
                ·rcases splitGap53 h.q.hp (by decide) (12) with g5|g5
                 ·linarith only[t2,g4,g5]
                 ·linarith only[t5,t3,t4,w8,t0,un,ay,ie,high.eq,q0,q2,j8,f4,g5]
               ·rcases step53 r (25) with g4|g4
                ·linarith only[t3,t4,ie,high.w5,q2,j8,g4]
                ·rcases splitGap53 h.q.hp (by decide) (12) with g5|g5
                 ·linarith only[t2,g4,g5]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with y3|y3
                  ·linarith only[t5,t2,w6,w8,un,ay,high.eq,q0,q2,q4,g7,j8,f4,y3]
                  ·linarith only[t5,t4,w6,un,ay,ie,high.eq,high.w5,q0,q2,q4,g7,g5,y3]
       ·linarith only[q3,g3]
      ·linarith only[t3,t4,w6,w8,t0,un,yn,ie,lm,la,high.eq,q0,q2,q9]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
       ·linarith only[t2,t3,t4,t9,lm,q2,q4]
       ·linarith only[t4,w6,w8,t0,un,ay,ie,lm,high.eq,high.w2,q0,q2,q9,q4]
      ·linarith only[t3,t4,w6,w8,t0,un,yn,cm,ie,lm,la,high.eq,q0,q9]
   ·rcases h.cash67 with q0|⟨q0,j1⟩
    ·linarith only[q3,q0]
    ·rcases step53 r (22) with q5|q5
     ·linarith only[t3,t4,hg,ie,lm,j7,q5]
     ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[t5,t2,t3,t4,w6,w8,ay,hg,high.eq,q3,q1,j7,j1,q6]
        ·linarith only[t5,t2,t7,w6,uv,ay,high.eq,q3,j5,q1,q5,q2,q4,q6]
       ·rcases step53 k (21) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith only[t2,t3,t4,w7,w8,ya,hg,high.eq,q4,q7,q8]
          ·linarith only[t3,t4,ie,high.w5,q5,q2,q6,q8]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith only[t5,t2,t3,t4,w6,w8,ya,hg,high.eq,q3,q1,j1,q4,q8]
          ·linarith only[t3,t4,ie,high.w5,q2,q6,q7,q8]
        ·rcases step53 r (23) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith only[hg,high.eq,j7,q6,q7,q8]
          ·linarith only[t5,t4,w6,uv,ie,lm,high.eq,q3,q1,j1,q2,q4,q7,q8]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·linarith only[t2,q7,q8]
          ·rcases step53 w (46) with j0|j0
           ·rcases step53 r (24) with j3|j3
            ·rcases step53 k (22) with j6|j6
             ·rcases splitMultiple53 hb0 (by decide) (2) with j8|j8
              ·linarith only[ya,hg,high.eq,q4,q6,j3,j8]
              ·linarith only[q7,j0,j6,j8]
             ·rcases splitMultiple53 hb0 (by decide) (2) with j8|j8
              ·linarith only[hg,high.eq,j7,j3,j6,j8]
              ·linarith only[t5,w6,uv,ay,ie,high.eq,high.w5,q3,j5,q1,q2,q8,j3,j8]
            ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
             ·linarith only[t5,t2,t7,w6,w8,uv,ay,high.eq,q3,q1,j1,q2,q6,j6]
             ·linarith only[t5,t7,w6,uv,ay,high.eq,high.w5,q3,q1,j1,q2,j0,j3,j6]
           ·rcases step53 k (22) with j3|j3
            ·rcases step53 r (25) with j6|j6
             ·linarith only[t3,t4,ie,high.w5,q2,j0,j6]
             ·rcases splitGap53 h.q.hp (by decide) (12) with j8|j8
              ·linarith only[t2,j6,j8]
              ·linarith only[t5,t3,t4,w8,ay,ie,high.eq,q3,q1,j1,q2,j0,j3,j8]
            ·rcases step53 r (25) with j6|j6
             ·linarith only[t3,t4,ie,high.w5,q2,j0,j6]
             ·rcases splitGap53 h.q.hp (by decide) (12) with j8|j8
              ·linarith only[t2,j6,j8]
              ·rcases splitMultiple53 hb0 (by decide) (2) with f4|f4
               ·linarith only[t5,t2,w6,w8,uv,ay,high.eq,q3,q1,j1,q2,j0,j3,f4]
               ·linarith only[t5,t4,w6,uv,ay,ie,high.eq,high.w5,q3,q1,j1,q2,j8,f4]
      ·linarith only[t3,t4,w6,w8,ay,ie,lm,high.eq,q3,q1,j7,j1,q2,q9]
      ·rcases step53 w (129) with q4|q4
       ·linarith only[t2,t3,t4,w6,w8,ay,high.eq,q3,q1,j7,j1,q2,q9,q4]
       ·rcases step53 p (3) with q6|q6
        ·rcases step53 r (65) with q7|q7
         ·linarith only[t3,t4,ie,lm,high.w5,j7,q4,q7]
         ·linarith only[t3,t4,w6,w8,ay,ie,high.eq,q1,j1,q2,q9,q4,q6,q7]
        ·rcases step53 r (65) with q7|q7
         ·linarith only[t3,t4,ie,lm,high.w5,j7,q4,q7]
         ·linarith only[t2,t3,t4,w6,w8,ay,high.eq,high.w5,q3,q1,j1,q2,q9,q7]
      ·linarith only[t3,t4,w6,w8,ay,cm,ie,lm,high.eq,q3,q1,j7,j1,q9]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (12) with q0|q0
    ·linarith only[t2,t3,t4,t9,t0,o7,ut,yn,cm,hg,la,high.eq,q1,q0]
    ·rcases h.bucket hg with q5|⟨q5,j9⟩|⟨q5,j9⟩|⟨q5,j9⟩
     ·linarith only[t5,t3,t4,w6,w8,t0,o7,ut,ay,ie,high.eq,q1,q0,q5]
     ·linarith only[t3,t4,w8,t0,o7,ut,yn,ie,la,hw,high.eq,q1,q5,j9]
     ·linarith only[t3,t4,t9,w7,w8,hw,high.eq,q1,q5]
     ·linarith only[t3,t4,t9,w7,w8,hw,high.eq,q1,q5]
   ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
    ·rcases step53 p (53) with q5|q5
     ·linarith only[t5,t3,t4,w6,o7,ut,yn,ie,high.eq,f9,f8,q1,q0,q5]
     ·linarith only[t5,t3,t4,w6,o7,ut,yn,ie,high.eq,high.w2,f9,q1,q0,q5]
    ·linarith only[t4,w6,w8,t0,o7,ut,yn,ie,la,high.eq,j5,f9,q0,j1]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
     ·linarith only[t2,t3,t4,t9,lm,q0,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·rcases h.vCases with q4|⟨q4,f3,g0,g1,g3,g6⟩
       ·rcases step53 r (64) with q6|q6
        ·linarith only[t3,w6,t0,o7,ut,yn,ie,lm,la,high.w2,q0,j1,q5,q6]
        ·rcases splitMultiple53 hb0 (by decide) (7) with q7|q7
         ·linarith only[t3,t4,w6,w8,t0,o7,ut,yn,ie,la,high.eq,q0,j1,q7]
         ·linarith only[t2,t7,w6,t0,o7,ut,ay,high.eq,q0,j1,q2,q4,q6,q7]
       ·linarith only[t2,t4,w6,w8,t0,o7,yn,high.eq,high.w2,q0,j1,q4,f3,g6]
      ·rcases step53 k (63) with q4|q4
       ·linarith only[t2,t3,t4,w6,w8,t0,o7,ut,ya,high.eq,q0,j1,q2,q4]
       ·rcases h.vCases with q6|⟨q6,y6,y9,o0,y7,o1⟩
        ·linarith only[t2,w6,t0,o7,ut,high.eq,j5,f9,q0,j1,q5,q2,q4,q6]
        ·linarith only[ya,q2,y6]
    ·linarith only[t4,w6,w8,t0,o7,ut,yn,cm,ie,la,high.eq,j5,f9,j1]
  ·rcases h.vCases with q1|⟨q1,j2,j7,f5,y2,y4⟩
   ·rcases step53 b (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
     ·linarith only[t2,t9,hg,lm,j5,q1,q5]
     ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
      ·rcases step53 a (2) with q4|q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·linarith only[t7,ay,high.eq,j5,f9,q1,q5,q2,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[t2,t7,t3,w7,w8,hg,high.eq,f9,q4,q7]
         ·linarith only[t5,t7,o7,ut,high.eq,j5,f8,q1,q0,q5,q2,q4,q6,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[t5,t2,t7,t3,w8,o7,h.pay.floor,ut,ay,hg,high.eq,f9,q0,q6]
        ·linarith only[t5,t7,o7,ut,ay,lm,high.eq,high.w5,j5,f8,q1,q0,q2,q6]
      ·linarith only[t7,w8,t0,o7,ut,yn,lm,la,high.eq,j5,q1,q0,q2,q9]
      ·linarith only[t7,w8,t0,o7,ut,yn,lm,la,high.eq,j5,q1,q0,q2,q9]
      ·linarith only[t7,w8,t0,o7,ut,yn,cm,lm,la,high.eq,j5,q1,q0,q9]
    ·linarith only[t2,w6,j5,q1,q0]
   ·linarith only[t2,t7,high.w2,f9,q1,j2]
  ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
   ·linarith only[t3,t4,hg,ie,lm,high.eq,j5,q1]
   ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
     ·rcases h.vCases with q2|⟨q2,q9,f0,j4,f7,y0⟩
      ·rcases step53 k (21) with q4|q4
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[t3,t4,w7,w8,ay,hg,ie,high.eq,j5,q5,q6]
        ·linarith only[t3,t4,ie,high.w5,q1,q0,q4,q6]
       ·rcases step53 r (22) with q6|q6
        ·linarith only[t3,hg,ie,lm,high.eq,j5,q1,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·linarith only[ay,high.eq,j5,q0,q5,q6,q7]
         ·linarith only[t1,ay,high.eq,j5,q0,q5,q7]
      ·linarith only[ie,high.w2,j5,q2,q9]
     ·rcases step53 k (21) with q2|q2
      ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
       ·linarith only[t3,t4,w7,w8,hg,ie,high.eq,j5,q2,q4]
       ·linarith only[t3,t4,ie,high.w5,q1,q0,q2,q4]
      ·rcases h.vCases with q4|⟨q4,f3,g0,g1,g3,g6⟩
       ·rcases step53 r (23) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[t1,hg,high.eq,j5,q2,q6,q7]
         ·linarith only[t5,t4,w6,o7,ut,ya,ie,lm,high.w5,f8,q0,q5,q4,q7]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·linarith only[t2,q6,q7]
         ·rcases step53 w (46) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
           ·linarith only[t1,hg,high.eq,j5,q2,q8,j0]
           ·linarith only[t5,w6,o7,ut,ay,ie,high.eq,high.w5,f8,q0,q4,q7,q8,j0]
          ·rcases step53 k (22) with j0|j0
           ·rcases step53 r (25) with j3|j3
            ·linarith only[t3,t4,ie,high.w5,q0,q8,j3]
            ·rcases splitGap53 h.q.hp (by decide) (12) with j6|j6
             ·linarith only[t2,j3,j6]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j8|j8
              ·linarith only[t3,w7,w8,ay,ie,high.eq,q0,q8,j0,j6,j8]
              ·rcases splitMultiple53 hb0 (by decide) (2) with f4|f4
               ·linarith only[t3,t4,w7,w8,hg,ie,high.eq,j5,j0,f4]
               ·linarith only[t3,t4,ie,high.w5,q0,j0,j6,f4]
           ·rcases step53 r (25) with j3|j3
            ·linarith only[t3,t4,ie,high.w5,q0,q8,j3]
            ·rcases splitGap53 h.q.hp (by decide) (12) with j6|j6
             ·linarith only[t2,j3,j6]
             ·rcases splitMultiple53 hb0 (by decide) (2) with j8|j8
              ·linarith only[t5,t3,t4,w7,w8,o7,ut,ay,hg,ie,high.eq,j5,f8,j8]
              ·linarith only[t5,t4,w6,o7,ut,ay,ie,high.eq,high.w5,f8,q0,q4,j6,j8]
       ·linarith only[ya,q5,f3]
    ·linarith only[t3,t4,w6,w8,t0,o7,ut,ay,ie,lm,high.eq,j5,q0,j1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·linarith only[t3,ay,ie,lm,high.eq,j5,q5]
     ·rcases step53 k (63) with q2|q2
      ·linarith only[t3,t4,w7,w8,ya,ie,high.eq,j5,q0,q5,q2]
      ·rcases h.vCases with q4|⟨q4,f3,g0,g1,g3,g6⟩
       ·rcases step53 w (129) with q6|q6
        ·linarith only[w6,w8,t0,o7,ut,ya,ie,high.eq,j5,q0,j1,q5,q4,q6]
        ·rcases step53 r (65) with q7|q7
         ·linarith only[t3,t4,ie,lm,high.eq,q0,q6,q7]
         ·rcases splitGap53 h.q.hp (by decide) (32) with q8|q8
          ·linarith only[t2,q7,q8]
          ·linarith only[t4,w6,w8,t0,o7,ut,ay,ie,high.eq,high.w5,q0,j1,q4,q8]
       ·linarith only[ie,high.w2,j5,q4,f3]
    ·linarith only[t3,t4,w6,w8,t0,o7,ut,ay,cm,ie,lm,high.eq,j5,j1]
  ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
   ·linarith only[t3,t4,hg,ie,lm,high.eq,j5,q1]
   ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
     ·rcases h.vCases with q2|⟨q2,q9,f0,j4,f7,y0⟩
      ·rcases step53 k (21) with q4|q4
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[t3,t4,w7,w8,ay,hg,ie,high.eq,j5,q5,q6]
        ·linarith only[t3,t4,ie,high.w5,q1,q0,q4,q6]
       ·rcases step53 r (22) with q6|q6
        ·linarith only[t3,hg,ie,lm,high.eq,j5,q1,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·linarith only[ay,high.eq,j5,q0,q5,q6,q7]
         ·linarith only[t1,ay,high.eq,j5,q0,q5,q7]
      ·linarith only[ie,high.w2,j5,q2,q9]
     ·rcases step53 k (21) with q2|q2
      ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
       ·linarith only[t3,t4,w7,w8,hg,ie,high.eq,j5,q2,q4]
       ·linarith only[t3,t4,ie,high.w5,q1,q0,q2,q4]
      ·rcases h.vCases with q4|⟨q4,f3,g0,g1,g3,g6⟩
       ·rcases step53 r (23) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[t1,hg,high.eq,j5,q2,q6,q7]
         ·linarith only[t5,t4,w6,o7,ut,ya,ie,lm,high.w5,f8,q0,q5,q4,q7]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·linarith only[t2,q6,q7]
         ·rcases step53 w (46) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
           ·linarith only[t1,hg,high.eq,j5,q2,q8,j0]
           ·linarith only[t5,w6,o7,ut,ay,ie,high.eq,high.w5,f8,q0,q4,q7,q8,j0]
          ·rcases step53 k (22) with j0|j0
           ·rcases step53 r (25) with j3|j3
            ·linarith only[t3,t4,ie,high.w5,q0,q8,j3]
            ·rcases splitGap53 h.q.hp (by decide) (12) with j6|j6
             ·linarith only[t2,j3,j6]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j8|j8
              ·linarith only[t3,w7,w8,ay,ie,high.eq,q0,q8,j0,j6,j8]
              ·rcases splitMultiple53 hb0 (by decide) (2) with f4|f4
               ·linarith only[t3,t4,w7,w8,hg,ie,high.eq,j5,j0,f4]
               ·linarith only[t3,t4,ie,high.w5,q0,j0,j6,f4]
           ·rcases step53 r (25) with j3|j3
            ·linarith only[t3,t4,ie,high.w5,q0,q8,j3]
            ·rcases splitGap53 h.q.hp (by decide) (12) with j6|j6
             ·linarith only[t2,j3,j6]
             ·rcases splitMultiple53 hb0 (by decide) (2) with j8|j8
              ·linarith only[t5,t3,t4,w7,w8,o7,ut,ay,hg,ie,high.eq,j5,f8,j8]
              ·linarith only[t5,t4,w6,o7,ut,ay,ie,high.eq,high.w5,f8,q0,q4,j6,j8]
       ·linarith only[ya,q5,f3]
    ·linarith only[t2,t3,w6,w8,t0,o7,ut,ay,ie,lm,high.eq,j5,q0,j1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·linarith only[t3,ay,ie,lm,high.eq,j5,q5]
     ·rcases step53 k (63) with q2|q2
      ·linarith only[t3,t4,w7,w8,ya,ie,high.eq,j5,q0,q5,q2]
      ·rcases h.vCases with q4|⟨q4,f3,g0,g1,g3,g6⟩
       ·rcases step53 w (129) with q6|q6
        ·linarith only[w6,w8,t0,o7,ut,ya,ie,high.eq,j5,q0,j1,q5,q4,q6]
        ·rcases step53 r (65) with q7|q7
         ·linarith only[t3,t4,ie,lm,high.eq,q0,q6,q7]
         ·rcases splitGap53 h.q.hp (by decide) (32) with q8|q8
          ·linarith only[t2,q7,q8]
          ·linarith only[t4,w6,w8,t0,o7,ut,ay,ie,high.eq,high.w5,q0,j1,q4,q8]
       ·linarith only[ie,high.w2,j5,q4,f3]
    ·linarith only[t3,t4,w6,w8,t0,o7,ut,ay,cm,ie,lm,high.eq,j5,j1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalWide71PriceProofE3263x105r0
section ProofsPriceNativeE32x69
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE32new69:EvenRules53 32 ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q1|⟨q1,j2,j7,f5,y2,y4⟩
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.so,un,ut,ue,yn,hg,hw,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,q1,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,q3,q1,j7,f5,y4]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,q3,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,cm,hg,lm,high.w2,q3,q1]
  ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j1⟩|q0|⟨q0,j1,f6,g2⟩|⟨q0,j1,f6,g2⟩
    ·rcases h.uCases with q5|⟨q5,j9,f1,f2,g8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5,q2]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,yn,hg,la,high.eq,q2,q4]
       ·rcases h.vCases with q6|⟨q6,y6,y9,o0,y7,o1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q3,q1,q2,q4,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,y7]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,um,ay,hg,high.eq,q0,f1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,lm,high.eq,q1,q0,q5,f1,q2]
    ·rcases step53 k (21) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·rcases splitGap53 h.q.hp (by decide) (12) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,yn,hg,la,high.eq,q2,q4]
       ·rcases step53 a (0) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (1) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,hg,la,hw,high.eq,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,av,yn,high.eq,q1,q4,q6,q7]
        ·rcases step53 k (19) with q7|q7
         ·rcases step53 r (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,q4,q6,q7,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,yn,la,high.eq,q1,q0,q7,q8]
         ·rcases h.vCases with q8|⟨q8,o4,o5,o2,o6,o3⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,yn,high.eq,q1,q0,q2,q4,q7,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,yn,ie,la,high.eq,q1,q0,q4,q8,o2,o3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,q3,q1,q0,q5,q2]
     ·rcases h.vCases with q2|⟨q2,q9,f0,j4,f7,y0⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,yn,high.eq,q1,q0,q5,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,yn,high.eq,q3,q1,q0,q2,q4]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,high.eq,q1,q0,q5,q2,y0,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,q3,q1,q0,q2,y0,q4]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j1,q5]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·rcases step53 k (19) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,hg,high.eq,j1,q5,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,hg,high.eq,j1,q5,q2,q4]
      ·rcases h.mains60 high.toHigh53 with ⟨q4,f3⟩|⟨q4,f3,g0,g1⟩|⟨q4,f3,g0,g1⟩|⟨q4,f3,g0,g1,g3⟩|⟨q4,f3,g0,g1,g3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q1,j1,f6,q5,q2,f3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q1,j1,f6,q5,q2,f3]
       ·rcases step53 k (26) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q1,j1,f6,q2,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q1,j1,f6,q5,f3,q6]
       ·rcases step53 k (26) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q1,j1,f6,q2,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q1,j1,f6,q5,f3,q6]
    ·rcases h.vCases with q5|⟨q5,j9,f1,f2,g8,y5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q2,q9⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4,f7⟩|⟨q2,q9,f0,j4,f7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j1,q4]
       ·rcases step53 w (43) with q6|q6
        ·rcases step53 k (21) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,q3,f6,q6,q7]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,f6,q6,q7,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,hg,high.eq,j1,q5,q4,q6,q8]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,high.eq,f6,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q1,q5,q9,f0,q6,q7]
      ·rcases step53 a (2) with q4|q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j1,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,f6,q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,q3,q1,q5,q9,q4,q6,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,high.eq,f6,q6]
        ·rcases step53 p (58) with q7|q7
         ·rcases step53 e (0) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q5,q9,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q3,q1,q5,q6,q8]
         ·rcases step53 e (0) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q5,q9,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q3,q1,q5,q6,q8]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j1,q4]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,q9,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·rcases step53 k (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,q3,q1,q5,q6,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,lm,high.eq,q1,j1,q5,q9,q4,q7,q8]
         ·rcases step53 k (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q6,q7,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q5,q7,q8]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j1,q4]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,q9,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·rcases step53 k (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,q3,q1,q5,q6,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,lm,high.eq,q1,j1,q5,q9,q4,q7,q8]
         ·rcases step53 k (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q6,q7,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,q5,q7,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j1,j9]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,q1,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,q1,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,high.w2,j2]
theorem fixed69x810:EvenRules53 32 ⟨1600002000,787412158,-1599999000,620734352,455783559,-729247294,-629409867,0,182311824,1108634808,3472806,50069406,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,uv,uk,ez,q3,q1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,re,un,ez,erz,q3,q0]
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,q3,q0,q5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ezr,erz,q3,j2,q0,q5]
     ·rcases step53 e (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,q3,q0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q2]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ez,erz,q3,j2,f5,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases step53 w (38) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,ya,cm,hg,ie,la,hw,high.eq,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,high.eq,q1,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j1⟩|q0|⟨q0,j1,f6,g2⟩|⟨q0,j1,f6,g2⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,av,cm,hg,ie,high.eq,q3,q0,q5]
     ·rcases step53 k (19) with q2|q2
      ·rcases step53 e (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,q1,q2,q4]
       ·rcases splitGap53 h.q.hp (by decide) (12) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,un,cm,hg,q3,q1,q5,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,cm,hg,q3,q5,q4,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pos,un,cm,hg,ie,q3,q1,q5,q2]
    ·rcases step53 e (0) with q5|q5
     ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,q3,q1,q0,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,ie,hw,high.eq,q3,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
     ·rcases splitGap53 h.q.hp (by decide) (12) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,la,high.eq,q3,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,q3,q1,q0,q5,q2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j1,q5]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q2|q2
      ·rcases step53 w (39) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,q3,q5,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,q3,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,q3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,cm,hg,high.eq,q3,f6]
  ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
   ·rcases h.vCases with q0|⟨q0,j1,f6,g2,y1,g9⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q5,j9⟩|q5|⟨q5,j9,f1,f2⟩|⟨q5,j9,f1,f2⟩
     ·rcases h.cash67 with q2|⟨q2,q9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,ay,ie,lm,high.eq,q3,q1,q0,q5,q9,q4,q6]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,ya,ie,lm,high.w5,q3,q1,q0,q5,q9,q4,q6,q7]
         ·rcases step53 k (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q1,q7,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,ie,high.eq,high.w5,q3,q1,q0,q5,q9,q4,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,lm,high.eq,q3,q1,q0,q9,q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,q3,q1,q0,q9,q4,q6,q7]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ya,ie,lm,high.w5,q3,q1,q0,q9,q4,q6,q7]
         ·rcases step53 k (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q1,q7,q8]
          ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
           ·rcases step53 w (45) with j3|j3
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,q1,q0,q9,q4,q7,q8,j3]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ie,high.eq,high.w5,q1,q0,q9,q4,q8,j0,j3]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,high.eq,high.w5,q3,q1,q0,q9,q4,j0]
     ·rcases h.mains60 high.toHigh53 with ⟨q2,q9⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4,f7⟩|⟨q2,q9,f0,j4,f7⟩
      ·rcases h.cash67 with q4|⟨q4,f3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,lm,high.eq,q3,q1,q0,q5,q2,f3]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
       ·rcases step53 p (53) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,q3,q1,q9,j4,q4,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,un,hg,ie,high.w2,q3,q4,q6]
       ·rcases step53 p (79) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q3,q1,q5,j4,q4,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,q0,q9,q4,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,q3,q1,q0,q5,q9,j4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q5,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q5,q9]
     ·rcases h.mains60 high.toHigh53 with ⟨q2,q9⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4,f7⟩|⟨q2,q9,f0,j4,f7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,q0,j9,f1,f2,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,q0,j9,f1,f2,q9]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j9,q4]
       ·rcases step53 k (26) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q3,q1,j9,f1,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q1,q0,f1,j4,q4,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j9,q4]
       ·rcases step53 k (26) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q3,q1,j9,f1,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q1,q0,f1,j4,q4,q6]
     ·rcases h.mains60 high.toHigh53 with ⟨q2,q9⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4,f7⟩|⟨q2,q9,f0,j4,f7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,q0,j9,f2,q9,f0]
      ·rcases step53 w (44) with q4|q4
       ·rcases step53 p (59) with q6|q6
        ·rcases step53 e (0) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q9,q7]
         ·rcases step53 k (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q3,q1,q0,q9,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,q1,q0,f2,q4,q7,q8]
        ·rcases step53 e (0) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q9,q7]
         ·rcases step53 k (26) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q3,q1,q0,q9,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,q1,q0,q4,q6,q7,q8]
       ·rcases step53 b (0) with q6|q6
        ·rcases step53 p (42) with q7|q7
         ·rcases step53 e (0) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q9,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.eq,high.w5,q3,q1,q0,f2,q4,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q0,q9,q4,q8]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,q1,q0,q9,q4,q8,j0]
           ·rcases step53 w (45) with j3|j3
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,q3,q0,f2,q9,q6,j0,j3]
            ·rcases splitGap53 h.q.hp (by decide) (12) with j6|j6
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,un,high.w5,q3,q1,q0,q9,q6,q7,j3,j6]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.w5,q3,q1,q0,q9,q6,q7,j6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q9,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·rcases step53 k (26) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,q3,q1,q0,j4,q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,lm,high.eq,q1,q0,j9,j4,q6,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,q1,f1,q4,q6]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,q3,q1,q0,j4,q4,q6]
        ·rcases step53 k (26) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q1,q6,q7]
         ·rcases splitGap53 h.q.hp (by decide) (12) with q8|q8
          ·rcases step53 w (45) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q1,q0,j4,q6,q7,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q1,q0,j4,q7,q8,j0]
          ·rcases step53 k (27) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q3,q1,j4,q8,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q3,q1,q0,j4,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·rcases step53 k (26) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,q3,q1,q0,j4,q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,lm,high.eq,q1,q0,j9,j4,q6,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,q1,f1,q4,q6]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,q3,q1,q0,j4,q4,q6]
        ·rcases step53 k (26) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q1,q6,q7]
         ·rcases splitGap53 h.q.hp (by decide) (12) with q8|q8
          ·rcases step53 w (45) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q1,q0,j4,q6,q7,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q1,q0,j4,q7,q8,j0]
          ·rcases step53 k (27) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q3,q1,j4,q8,j0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,q3,q1,q0,j4,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ie,high.eq,high.w2,q3,q1,q0,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ie,lm,high.eq,high.w2,q1,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ie,lm,high.eq,high.w2,q1,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,j2]
theorem fixed69x811:EvenRules53 32 ⟨69188205,44153737,-97759282,25021012,27674507,-44272810,-31876860,0,11068203,80936866,1082057,7288354,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩|⟨q1,j2,j7,f5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,re,un,ez,erz,q3,q1]
   ·rcases step53 r (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,ezr,q3,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ezr,erz,q3,j2,q0,q5]
     ·rcases step53 e (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,q3,q0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q2]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,q3,j2,j7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ez,erz,q3,j2,f5,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,q3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q1|⟨q1,j2,j7,f5,y2,y4⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,ie,q3,q1,j7,f5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases step53 w (38) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,hw,high.eq,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,high.eq,q1,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j1⟩|q0|⟨q0,j1,f6,g2⟩|⟨q0,j1,f6,g2⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,cm,hg,high.eq,q3,q0,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,cm,hg,ie,q3,q1,q5]
    ·rcases h.bucket hg with q5|⟨q5,j9⟩|⟨q5,j9⟩|⟨q5,j9⟩
     ·rcases step53 e (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,q3,q1,q0,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,un,hg,high.eq,q3,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,hw,high.eq,q3,q5,j9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j1,q5]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,q3,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,q3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,cm,hg,high.eq,q3,f6]
  ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
   ·rcases h.vCases with q0|⟨q0,j1,f6,g2,y1,g9⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q5,j9⟩|q5|⟨q5,j9,f1,f2⟩|⟨q5,j9,f1,f2⟩
     ·rcases h.cash67 with q2|⟨q2,q9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,lm,high.eq,high.w5,q3,q1,q0,q5,q9]
     ·rcases h.mains60 high.toHigh53 with ⟨q2,q9⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4,f7⟩|⟨q2,q9,f0,j4,f7⟩
      ·rcases h.cash67 with q4|⟨q4,f3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ie,lm,high.eq,q3,q1,q0,q5,q2,f3]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
       ·rcases step53 p (53) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,q3,q1,q9,j4,q4,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,hg,high.w2,q3,q4,q6]
       ·rcases step53 p (79) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q3,q1,q5,j4,q4,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,q0,q9,q4,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,lm,high.eq,q3,q1,q0,q5,q9,j4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q5,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q5,q9]
     ·rcases h.mains60 high.toHigh53 with ⟨q2,q9⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4,f7⟩|⟨q2,q9,f0,j4,f7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,q0,j9,f1,f2,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,q0,j9,f1,f2,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q3,q1,j9,f1,j4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q3,q1,j9,f1,j4]
     ·rcases h.mains60 high.toHigh53 with ⟨q2,q9⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4⟩|⟨q2,q9,f0,j4,f7⟩|⟨q2,q9,f0,j4,f7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,q0,j9,f2,q9,f0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q4|q4
       ·rcases splitGap53 h.q.hp (by decide) (12) with q6|q6
        ·rcases step53 b (0) with q7|q7
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
           ·rcases step53 k (26) with j3|j3
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q3,q1,q0,q9,j3]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,lm,high.eq,q1,q0,f2,q9,q7,j0,j3]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,q3,q1,q0,f2,q9,q7,q8,j0]
          ·rcases step53 w (45) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,q3,q0,f2,q6,q7,q8,j0]
           ·rcases step53 i (0) with j3|j3
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q6,j0,j3]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q9,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q9,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q1,q0,f2,q9,q4,q6]
       ·rcases step53 k (27) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,high.eq,high.w5,q3,q1,q0,q9,q4,q6]
        ·rcases step53 e (0) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,q9,q7]
         ·rcases step53 w (47) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,q0,q4,q6,q7,q8]
          ·rcases step53 r (27) with j0|j0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q0,q9,q8,j0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with j3|j3
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j0,j3]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with j6|j6
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,q3,q1,q0,q7,j3,j6]
             ·rcases step53 b (0) with j8|j8
              ·rcases step53 i (0) with f4|f4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,q3,q1,q0,q7,j6,j8,f4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q9,f4]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,q9,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q1,q0,j4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q1,q0,j4]
    ·rcases h.mains60 high.toHigh53 with ⟨q5,j9⟩|⟨q5,j9,f1,f2⟩|⟨q5,j9,f1,f2⟩|⟨q5,j9,f1,f2,g8⟩|⟨q5,j9,f1,f2,g8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[y1,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,high.w2,q3,q1,q0,j1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q0,j1,f1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j1,j9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j1,j9]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ie,lm,high.eq,high.w2,q1,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ie,lm,high.eq,high.w2,q1,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE32x69
