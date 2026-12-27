import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofE6463x289tr2
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x289tr2:EvenRules53 64 ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w4:=h.pay.pos;have w6:=h.q.he.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩
   ·linarith only[m0,w6,h.q.hv.1,w9,h.q.hr,m9,x1,w4,ezr,q3,q2]
   ·rcases step53 k (-1) with q0|q0
    ·linarith only[m0,w6,h.q.hv.1,w9,h.q.hr,x1,w4,w0,ut,erz,q0]
    ·linarith only[m0,w6,h.q.hr,m9,w4,w0,ut,ezr,erz,q3,q0]
   ·linarith only[m0,w6,w9,m9,x1,w4,w0,ut,kz,q3,j4,j9]
   ·linarith only[m0,w6,w9,m9,x1,w4,w0,ut,kz,q3,j4,j9]
   ·linarith only[m0,w6,w9,m9,x1,w4,w0,ut,kz,q3,j4,j9]
   ·linarith only[m0,w6,w9,m9,x1,w4,w0,ut,q3,j4,j9,f2]
   ·linarith only[m0,w6,w9,m9,x1,w4,w0,ut,q3,j4,j9,f2]
  ·linarith only[m0,w6,h.q.hv.1,w9,m9,x1,w0,h.pay.floor,ut,az,hz.hw,q3]
  ·linarith only[m0,w6,w9,h.q.hK,m9,x1,w4,w0,uk,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w3:=h.pay.floor;have w4:=h.pay.pos;have w6:=h.q.he.1;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m2:=h.q.hi;have m4:=h.q.ha;have m9:=h.bi;have x0:=h.b0;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases splitGap53 h.q.hp (by decide) (25) with q2|q2
   ·linarith only[w8,x0,w4,w0,av,yn,ya,cm,hg,ie,la,high.eq,q3,q2]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j2⟩|q0|⟨q0,j2,g4,g1⟩|⟨q0,j2,g4,g1⟩
    ·rcases h.uCases with q1|⟨q1,j3,f9,g2,y0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·exfalso;linarith only[q0,q1,q4]
      ·rcases step53 k (38) with q5|q5
       ·linarith only[w6,w8,x0,x1,w4,un,cm,hg,ie,q2,q4,q5]
       ·linarith only[w6,m2,m9,w4,un,cm,hg,ie,q3,q2,q4,q5]
     ·linarith only[w6,w8,x0,x1,w4,um,cm,hg,ie,high.eq,q3,q0,f9]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·rcases step53 k (38) with q4|q4
      ·linarith only[m0,w6,w8,x0,x1,w4,un,ut,hg,ie,q2,q4]
      ·linarith only[m0,w6,m2,m9,w4,w0,ut,hg,ie,q3,q2,q4]
     ·linarith only[w8,m4,x0,x1,w4,w0,av,ie,hw,high.eq,q3,q1,j3]
     ·exfalso;linarith only[w8,w9,m4,x0,x1,hw,high.eq,q3,q1]
     ·exfalso;linarith only[w8,w9,m4,x0,x1,hw,high.eq,q3,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·exfalso;linarith only[ay,j2,q1]
     ·rcases step53 r (52) with q4|q4
      ·exfalso;linarith only[w8,x0,x1,hg,ie,high.eq,q3,q2,j2,q4]
      ·linarith only[w6,m2,m9,x1,w4,w0,ut,cm,hg,ie,q3,q4]
    ·linarith only[w7,w8,x0,x1,w0,w3,ut,cm,hg,ie,high.eq,q3,g4]
  ·rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q0,j2⟩|⟨q0,j2,g4,g1⟩|⟨q0,j2,g4,g1⟩|⟨q0,j2,g4,g1,y1⟩|⟨q0,j2,g4,g1,y1⟩
    ·rcases h.cash67 with q1|⟨q1,j3⟩
     ·exfalso;linarith only[q0,q1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases step53 k (53) with q5|q5
       ·linarith only[m0,w8,m9,w3,un,ay,ie,lm,high.eq,q3,q2,j3,q4,q5]
       ·rcases splitGap53 h.modT (by decide) (22) with q6|q6
        ·rcases step53 p (58) with q7|q7
         ·exfalso;linarith only[w6,m2,un,ay,lm,high.eq,q2,j3,q4,q5,q6,q7]
         ·rcases step53 T (87) with q8|q8
          ·rcases step53 p (62) with j0|j0
           ·exfalso;linarith only[w6,m2,un,ay,lm,high.eq,q2,j3,q4,q5,q8,j0]
           ·rcases splitGap53 h.modT (by decide) (21) with q9|q9
            ·linarith only[m0,w6,m2,m9,un,ay,ie,lm,high.eq,q2,j3,q4,q5,q9]
            ·exfalso;linarith only[un,q8,q9]
          ·rcases step53 w (86) with j0|j0
           ·linarith only[m0,w6,m2,m9,un,ie,lm,high.eq,q2,j3,q5,q6,j0]
           ·linarith only[m0,w8,m9,un,ay,ie,lm,high.eq,q2,j3,q4,q5,q6,j0]
        ·rcases step53 p (53) with q7|q7
         ·rcases step53 r (44) with q8|q8
          ·linarith only[m0,w8,m9,w3,un,ie,lm,high.eq,q2,q5,q6,q7,q8]
          ·linarith only[m0,w8,m9,w3,un,ay,ie,high.eq,q3,q2,j3,q4,q7,q8]
         ·rcases step53 a (2) with q8|q8
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
           ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
            ·linarith only[m0,w8,m4,m9,un,hg,ie,high.eq,high.w2,j3,q5,q7,q9]
            ·linarith only[m0,w6,m2,m9,w3,un,ay,ie,high.eq,q3,q2,j3,j0,q9]
           ·rcases step53 w (86) with q9|q9
            ·linarith only[m0,w6,m2,m9,w3,un,ya,hg,ie,high.eq,q5,q6,j0,q9]
            ·exfalso;linarith only[w8,w9,ie,lm,high.eq,q2,q8,q9]
          ·rcases step53 r (44) with j0|j0
           ·linarith only[m0,w8,m9,un,hg,ie,lm,high.eq,j3,q5,q7,q8,j0]
           ·linarith only[m0,w6,m2,m9,w3,un,ay,ie,high.eq,q3,q2,j3,q4,j0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q5|q5
       ·linarith only[m0,w8,m9,w3,un,ya,ie,lm,high.w5,q3,q2,j3,q4,q5]
       ·rcases step53 p (47) with q6|q6
        ·rcases step53 a (6) with q7|q7
         ·linarith only[m0,w8,m9,w3,un,ie,high.eq,q3,q2,j3,q5,q6,q7]
         ·rcases step53 T (83) with q8|q8
          ·exfalso;linarith only[w8,w3,un,ie,high.eq,high.w5,q3,q2,j3,q6,q7,q8]
          ·rcases h.uCases with j0|⟨j0,o3,o4,o5,o6⟩
           ·rcases step53 k (53) with q9|q9
            ·exfalso;linarith only[w8,w9,ie,high.w5,q3,q2,q5,q9]
            ·linarith only[m0,w8,m9,w3,un,ie,high.eq,high.w5,q2,j3,q6,q8,q9]
           ·rcases step53 k (53) with q9|q9
            ·exfalso;linarith only[w8,w9,ie,high.w5,q3,q2,q5,q9]
            ·linarith only[m0,w8,m9,w3,ie,high.eq,high.w5,q3,q2,j3,q6,j0,q9]
        ·rcases step53 k (53) with q7|q7
         ·exfalso;linarith only[w8,w9,ie,high.w5,q3,q2,q5,q7]
         ·rcases splitGap53 h.modT (by decide) (21) with q8|q8
          ·rcases step53 p (48) with j0|j0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q9|q9
            ·exfalso;linarith only[w6,w3,un,ay,high.eq,high.w5,q2,j3,q7,q8,j0,q9]
            ·rcases step53 T (83) with j5|j5
             ·exfalso;linarith only[w6,w8,un,ie,high.eq,high.w5,q3,q2,j3,q7,j0,j5]
             ·rcases h.uCases with j7|⟨j7,o7,o8,o9,t0⟩
              ·linarith only[m0,w6,m2,m9,ya,ie,high.eq,high.w5,q2,q6,q7,q9,j5,j7]
              ·linarith only[m0,w6,m2,m9,uv,high.eq,high.w5,q2,j3,q6,q7,q8,j7]
           ·rcases step53 r (47) with q9|q9
            ·rcases splitGap53 h.q.hp (by decide) (23) with j5|j5
             ·linarith only[m0,w6,m2,m9,un,ie,high.eq,high.w5,q2,j3,q7,q8,j5]
             ·exfalso;linarith only[w6,q9,j5]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j5|j5
             ·linarith only[m0,w6,m2,m9,un,ay,ie,high.eq,q3,q2,j3,q8,q9,j5]
             ·rcases step53 T (83) with j7|j7
              ·linarith only[m0,w6,m2,m9,un,ie,high.eq,high.w5,q3,q2,j3,q7,j7]
              ·linarith only[m0,w6,m2,m9,ya,ie,high.w5,q2,j3,q7,j0,q9,j5,j7]
          ·rcases step53 w (88) with j0|j0
           ·linarith only[m0,w6,m2,m9,w3,un,ie,high.eq,q2,q5,q7,q8,j0]
           ·linarith only[m0,w6,w8,m9,w3,un,ie,high.eq,high.w5,q2,q7,q8,j0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[w8,w9,m4,hg,lm,high.eq,j2,q4]
      ·linarith only[m0,w9,m9,w0,ut,high.eq,q3,q2,j2,g4,g1,q1,q4]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j1⟩|q4|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[m0,w6,m2,m9,w0,ut,ie,high.eq,q3,q2,g1,q1,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exfalso;linarith only[ay,j1,q5]
       ·rcases step53 p (189) with q6|q6
        ·linarith only[m0,w8,m9,w0,ut,ie,high.eq,q3,q2,j2,q1,j8,q6]
        ·linarith only[m0,w6,m2,m9,w0,ut,ya,ie,high.eq,q3,q2,j2,q5,q6]
      ·linarith only[m0,m2,m9,w0,ut,ie,high.eq,q3,q2,j2,g4,q1,j8]
    ·rcases h.vCases with q1|⟨q1,j3,f9,g2,y0,g8⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j1⟩|q4|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[m0,m2,m9,w0,ut,lm,high.eq,q3,q2,j2,g1,q1,q4]
      ·linarith only[m0,m2,m9,w0,ut,high.eq,q3,q2,j2,q1,j1,f3,j8]
      ·rcases step53 a (18) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (25) with q7|q7
         ·rcases step53 a (14) with q8|q8
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with j0|j0
           ·rcases splitGap53 h.q.hp (by decide) (24) with q9|q9
            ·rcases step53 k (54) with j5|j5
             ·rcases step53 b (0) with j7|j7
              ·rcases step53 i (0) with f1|f1
               ·rcases step53 a (7) with f5|f5
                ·rcases step53 r (46) with f7|f7
                 ·linarith only[m0,m2,w0,ut,high.eq,high.w5,q3,q2,j2,q1,j8,j7,f7]
                 ·exfalso;linarith only[high.eq,q3,q2,j5,f5,f7]
                ·exfalso;linarith only[high.eq,high.w5,q3,q2,j2,q1,j5,f1,f5]
               ·exfalso;linarith only[w7,j2,q1,f1]
              ·exfalso;linarith only[w7,m9,j2,q1,j7]
             ·linarith only[m0,m2,m9,w0,ut,high.eq,high.w5,q2,j2,q1,j8,q9,j5]
            ·linarith only[m0,m2,m9,w0,ut,ay,high.eq,q3,q2,j2,q1,j8,j0,q9]
           ·rcases step53 r (50) with q9|q9
            ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,j2,q1,j0,q9]
            ·linarith only[m0,m2,m9,w0,ut,high.eq,q3,q2,q1,j8,q7,q8,q9]
          ·rcases step53 k (54) with j0|j0
           ·exfalso;linarith only[w7,high.eq,high.w5,q3,q2,j2,q1,q8,j0]
           ·rcases step53 b (0) with q9|q9
            ·rcases step53 i (0) with j5|j5
             ·rcases step53 p (74) with j7|j7
              ·exfalso;linarith only[w7,high.eq,high.w5,q2,q1,j8,q7,j0,j5,j7]
              ·linarith only[m0,w0,ut,hg,high.eq,high.w5,q3,q1,q7,q8,q9,j5,j7]
             ·exfalso;linarith only[w7,j2,q1,j5]
            ·exfalso;linarith only[w7,m9,j2,q1,q9]
         ·linarith only[m0,m2,m9,w0,ut,ay,high.eq,q3,q2,j2,q1,j8,q6,q7]
        ·rcases step53 w (93) with q7|q7
         ·linarith only[m0,m2,m9,w0,ut,ya,hg,high.eq,q3,j2,q1,j8,q6,q7]
         ·exfalso;linarith only[w7,high.eq,high.w5,q2,j2,q1,q5,q7]
       ·rcases step53 p (52) with q6|q6
        ·rcases step53 e (0) with q7|q7
         ·exfalso;linarith only[m2,j2,q1,q7]
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 i (0) with j0|j0
           ·exfalso;linarith only[w3,high.eq,high.w5,q3,q2,q5,q6,q7,j0]
           ·exfalso;linarith only[w7,j2,q1,j0]
          ·exfalso;linarith only[w7,m9,j2,q1,q8]
        ·rcases step53 e (0) with q7|q7
         ·exfalso;linarith only[m2,j2,q1,q7]
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 i (0) with j0|j0
           ·rcases step53 p (54) with q9|q9
            ·exfalso;linarith only[w3,high.eq,high.w5,q3,q2,q5,q7,j0,q9]
            ·rcases step53 k (55) with j5|j5
             ·exfalso;linarith only[high.eq,high.w5,q3,q2,q5,q7,j0,j5]
             ·linarith only[m0,w0,w3,ut,high.eq,high.w5,q2,q1,q5,q7,q8,j0,j5]
           ·exfalso;linarith only[w7,j2,q1,j0]
          ·exfalso;linarith only[w7,m9,j2,q1,q8]
     ·exfalso;linarith only[w7,m2,high.w2,g4,q1,j3]
    ·linarith only[m0,w6,w8,m9,w0,ut,ie,lm,high.eq,high.w5,q3,q2,g1]
    ·linarith only[m0,w6,w8,m9,w0,ut,ie,lm,high.eq,high.w5,q3,q2,g1]
   ·linarith only[w6,m2,m9,x1,w4,w0,av,ie,lm,la,high.eq,q2,j4]
   ·linarith only[w6,m2,m9,x1,w4,w0,av,ie,lm,la,high.eq,q2,j4]
   ·linarith only[w6,w8,m9,x1,w4,w0,ut,cm,ie,lm,high.eq,high.w2,j4]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x289tr2
section ProofsLocalPay71PriceProofE6463x98
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x98:EvenRules53 1024 ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m2:=h.q.hi;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q2|⟨q2,j4,j9,f2,y2,y3⟩
   ·rcases step53 k (0) with q0|q0
    ·rcases step53 i (0) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q4|q4
      ·linarith only[m0,w7,m2,h.q.hK,m9,x1,un,ut,hg,q2,q4]
      ·linarith only[m0,w8,h.b0,x1,un,ut,ue,hg,q0,q1,q4]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[m0,w7,w8,h.b0,x1,re,un,ut,hg,q1,q4]
      ·exfalso;linarith only[w8,w9,hw,q0,q4]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[m0,w7,m2,m9,un,ut,hg,q2,q0,q1,q4]
      ·exfalso;linarith only[w8,w9,hw,q3,q4]
     ·rcases step53 k (1) with q4|q4
      ·rcases step53 w (3) with q5|q5
       ·rcases step53 i (0) with q6|q6
        ·linarith only[m0,w7,w8,h.b0,x1,un,ut,hg,q1,q4,q6]
        ·linarith only[m0,w7,m9,un,ut,hg,q2,q0,q1,q5,q6]
       ·linarith only[m0,w7,w8,h.b0,x1,un,ut,hg,hw,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
       ·linarith only[m0,w7,m2,m9,un,ut,hg,hw,q2,q4,q5]
       ·linarith only[m0,w7,w8,h.b0,x1,un,ut,hg,hw,q3,q5]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q1|q1
     ·rcases step53 k (1) with q4|q4
      ·linarith only[m0,w7,m2,m9,w0,un,hg,q2,j9,f2,q4]
      ·linarith only[m0,w7,m2,m9,w0,un,hg,q2,j9,q1,q4]
     ·linarith only[m0,w7,m2,h.b0,x1,w0,un,hg,q2,q0,q1]
    ·exfalso;linarith only[w9,hw,q3,q2,q0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·linarith only[m0,w7,m2,m9,un,ut,uv,hg,q3,q2,q0]
    ·linarith only[m0,w7,m2,m9,un,ut,uv,hg,hw,q2,q0]
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q1|⟨q1,j3,f9,g2,y0,g8⟩
     ·linarith only[m0,w7,m2,m9,x1,un,ut,hg,hw,q3,q1]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[m0,w7,m2,m9,w0,un,hg,q3,q1,g2,q4]
      ·exfalso;linarith only[w9,hw,q0,q1,q4]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[m0,w7,m2,m9,un,ut,uv,hg,q0,q1,q4]
      ·linarith only[m0,w7,m2,m9,un,ut,uv,hg,hw,q1,q4]
     ·rcases step53 k (4) with q4|q4
      ·rcases h.vCases with q5|⟨q5,f0,g7,f6,y8,t1⟩
       ·linarith only[m0,w7,m2,m9,x1,un,ut,hg,hw,q0,q5]
       ·linarith only[m0,w7,m2,m9,w0,un,hg,q1,q4,q5,f6]
      ·linarith only[m0,w7,m2,m9,x1,un,ut,uv,hg,hw,q4]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m2:=h.q.hi;have m9:=h.bi;have x0:=h.b0;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q3|⟨q3,j6,g3,f4,y4,t2⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·rcases splitGap53 h.q.hp (by decide) (409) with q0|q0
    ·rcases step53 i (0) with q1|q1
     ·exfalso;linarith only[w7,w8,h.q.ha,x0,hg,la,high.eq,q2,q0,q1]
     ·rcases step53 w (1229) with q4|q4
      ·linarith only[w7,h.q.ha,x0,un,ut,cm,hg,la,high.eq,q3,q1,q4]
      ·exfalso;linarith only[w7,w8,w9,x0,x1,q2,q0,q4]
    ·linarith only[w7,m2,w8,x0,x1,un,ut,cm,hg,q2,q0]
   ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q1,j3⟩|⟨q1,j3,f9,g2⟩|⟨q1,j3,f9,g2⟩|⟨q1,j3,f9,g2,y0⟩|⟨q1,j3,f9,g2,y0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·exfalso;linarith only[w7,w8,w9,av,hg,lm,q1,q4,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·linarith only[m0,m2,m9,ay,lm,high.eq,q3,q2,q0,q1,q4,q5,q6]
        ·rcases step53 k (853) with q7|q7
         ·linarith only[m0,w7,m9,high.w5,q3,q2,q0,q1,q4,q5,q7]
         ·linarith only[m0,w7,m2,m9,high.w5,q3,q2,q0,q1,q4,q7]
      ·rcases h.cash67 with q5|⟨q5,f0⟩
       ·exfalso;linarith only[q1,q5]
       ·rcases splitGap53 h.q.hp (by decide) (341) with q6|q6
        ·rcases step53 p (6802) with q7|q7
         ·rcases step53 k (853) with q8|q8
          ·rcases step53 b (0) with j0|j0
           ·linarith only[m0,w7,un,lm,high.eq,q3,q2,q0,q4,q6,q8,j0]
           ·linarith only[m0,w7,m9,un,lm,high.eq,q3,q2,q0,q4,q6,j0]
          ·linarith only[m0,w7,m2,m9,un,lm,high.eq,q3,q0,f0,q6,q7,q8]
         ·rcases step53 k (853) with q8|q8
          ·rcases step53 b (0) with j0|j0
           ·linarith only[m0,w7,un,lm,high.eq,q3,q2,q0,q4,q6,q8,j0]
           ·linarith only[m0,w7,m9,un,lm,high.eq,q3,q2,q0,q4,q6,j0]
          ·linarith only[m0,w7,m2,m9,un,lm,high.eq,q3,q0,q4,q6,q8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·linarith only[m0,m2,m9,un,ay,lm,high.eq,q3,q2,q0,q4,q6,q7]
         ·rcases step53 k (853) with q8|q8
          ·rcases step53 p (6784) with j0|j0
           ·rcases step53 b (0) with q9|q9
            ·linarith only[m0,un,ya,high.eq,high.w5,q3,q2,q0,q4,q6,q7,q8,q9]
            ·rcases step53 k (852) with j5|j5
             ·exfalso;linarith only[w8,w9,ie,high.w5,q2,q0,q6,j5]
             ·rcases splitGap53 h.q.hp (by decide) (342) with j7|j7
              ·linarith only[m0,w7,m9,un,high.eq,high.w5,q3,q0,f0,j0,q9,j5,j7]
              ·exfalso;linarith only[w8,w9,ie,high.w5,q2,q0,q8,j7]
           ·rcases step53 b (0) with q9|q9
            ·linarith only[m0,un,ya,high.eq,high.w5,q3,q2,q0,q4,q6,q7,q8,q9]
            ·rcases step53 k (852) with j5|j5
             ·exfalso;linarith only[w8,w9,ie,high.w5,q2,q0,q6,j5]
             ·rcases splitGap53 h.q.hp (by decide) (342) with j7|j7
              ·linarith only[m0,w7,m9,un,high.w5,q3,q0,q4,q9,j5,j7]
              ·exfalso;linarith only[w8,w9,ie,high.w5,q2,q0,q8,j7]
          ·rcases splitGap53 h.q.hp (by decide) (342) with j0|j0
           ·rcases step53 w (1367) with q9|q9
            ·linarith only[m0,w7,m2,m9,un,ya,hg,high.eq,q3,q4,q7,q8,q9]
            ·linarith only[m0,w7,m9,un,high.w5,q3,q0,q4,q8,j0,q9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with q9|q9
            ·linarith only[m0,m2,m9,un,ay,high.eq,high.w5,q3,q0,q4,q8,j0,q9]
            ·rcases step53 k (854) with j5|j5
             ·rcases step53 p (6790) with j7|j7
              ·rcases step53 b (0) with f1|f1
               ·linarith only[m0,w7,un,ya,high.eq,high.w5,q3,q2,q0,f0,q9,j5,j7,f1]
               ·linarith only[m0,w7,m9,un,high.w5,q3,q2,q0,q4,q8,f1]
              ·rcases step53 b (0) with f1|f1
               ·linarith only[m0,w7,un,ya,high.eq,high.w5,q3,q2,q0,q4,q9,j5,f1]
               ·linarith only[m0,w7,m9,un,high.w5,q3,q2,q0,q4,q8,f1]
             ·linarith only[m0,w7,m2,m9,un,high.w5,q3,q2,q0,q4,j5]
     ·linarith only[m0,m2,h.q.ha,m9,w0,un,lm,high.eq,q3,q2,q0,f9]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j1⟩|q4|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩
      ·exfalso;linarith only[q1,q4]
      ·rcases step53 k (853) with q5|q5
       ·exfalso;linarith only[w7,lm,high.eq,q3,q2,q0,j3,q5]
       ·linarith only[m0,w7,m2,m9,w0,un,lm,high.eq,q3,q0,q4,q5]
      ·linarith only[m0,m2,m9,w0,un,high.eq,q3,q2,q0,j3,j1,f3]
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·exfalso;linarith only[w7,hg,lm,q3,j3,j1,q5]
       ·rcases step53 p (3352) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·exfalso;linarith only[ay,high.eq,high.w5,q3,q2,q0,j3,j8,q5,q6,q7]
         ·rcases step53 a (4) with q8|q8
          ·exfalso;linarith only[high.eq,high.w5,q3,q2,q0,j3,j8,q5,q6,q8]
          ·rcases step53 r (685) with j0|j0
           ·exfalso;linarith only[w7,hg,high.eq,high.w5,q3,j3,q8,j0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with q9|q9
            ·exfalso;linarith only[w7,j0,q9]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j5|j5
             ·linarith only[m0,m2,m9,w0,un,ay,high.eq,q3,q2,q0,j3,q9,j5]
             ·rcases step53 k (854) with j7|j7
              ·rcases step53 b (0) with f1|f1
               ·linarith only[m0,w0,un,ya,high.eq,high.w5,q3,q2,q0,q9,j5,j7,f1]
               ·exfalso;linarith only[w7,m9,q3,j3,f1]
              ·linarith only[m0,w7,m2,m9,w0,un,high.w5,q3,q2,q0,j7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·linarith only[m0,m2,m9,w0,un,ay,high.eq,q3,q2,q0,j3,q5,q7]
         ·rcases step53 k (853) with q8|q8
          ·exfalso;linarith only[w7,high.w5,q3,q2,q0,j3,q5,q8]
          ·rcases splitGap53 h.q.hp (by decide) (342) with j0|j0
           ·rcases step53 p (3356) with q9|q9
            ·rcases step53 a (4) with j5|j5
             ·exfalso;linarith only[w7,high.eq,q3,q0,j3,j8,q5,q8,q9,j5]
             ·exfalso;linarith only[w7,hg,high.eq,high.w5,q3,j3,j0,j5]
            ·rcases step53 w (1367) with j5|j5
             ·linarith only[m0,w7,m2,m9,w0,un,hg,q3,q5,q8,j5]
             ·exfalso;linarith only[w7,high.w5,q3,q0,j3,j0,j5]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with q9|q9
            ·linarith only[m0,m2,m9,w0,un,ay,high.eq,q3,q2,q0,j3,j0,q9]
            ·rcases step53 k (854) with j5|j5
             ·rcases step53 b (0) with j7|j7
              ·linarith only[m0,w7,w0,un,ya,high.eq,high.w5,q3,q2,q0,q9,j5,j7]
              ·exfalso;linarith only[w7,m9,q3,j3,j7]
             ·linarith only[m0,w7,m2,m9,w0,un,high.w5,q3,q2,q0,j5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·exfalso;linarith only[w8,w9,hg,ie,lm,high.eq,j3,q5]
       ·linarith only[m0,m2,m9,w0,un,ay,lm,high.eq,q3,q2,q0,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·exfalso;linarith only[w7,w8,w9,ya,hg,lm,q4,q5]
       ·rcases step53 r (684) with q6|q6
        ·exfalso;linarith only[w8,ya,hg,ie,lm,q4,q5,q6]
        ·rcases step53 k (852) with q7|q7
         ·exfalso;linarith only[w8,w9,ie,high.w5,q2,q0,q5,q7]
         ·rcases step53 p (6777) with q8|q8
          ·rcases step53 b (0) with j0|j0
           ·linarith only[m0,w0,un,ie,high.eq,high.w5,q3,q2,q0,g2,q6,q8,j0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with q9|q9
            ·linarith only[m0,m9,w0,un,high.w5,q3,q0,f9,q6,q7,q9]
            ·linarith only[m0,w7,m9,w0,un,high.w5,q3,q2,q0,j0,q9]
          ·rcases step53 b (0) with j0|j0
           ·rcases step53 k (853) with q9|q9
            ·linarith only[m0,w0,un,high.w5,q3,q2,q0,f9,q6,j0,q9]
            ·linarith only[m0,m2,w0,un,high.w5,q3,q2,q0,f9,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (342) with q9|q9
            ·linarith only[m0,m9,w0,un,high.w5,q3,q0,f9,q6,q7,q9]
            ·linarith only[m0,w7,m9,w0,un,high.w5,q3,q2,q0,j0,q9]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·exfalso;linarith only[w8,w9,hg,ie,lm,high.eq,j3,q5]
       ·linarith only[m0,m2,m9,w0,un,ay,lm,high.eq,q3,q2,q0,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·exfalso;linarith only[w7,w8,w9,ya,hg,lm,q4,q5]
       ·rcases step53 r (684) with q6|q6
        ·exfalso;linarith only[w8,ya,hg,ie,lm,q4,q5,q6]
        ·rcases step53 k (852) with q7|q7
         ·exfalso;linarith only[w8,w9,ie,high.w5,q2,q0,q5,q7]
         ·rcases step53 p (6777) with q8|q8
          ·rcases step53 b (0) with j0|j0
           ·linarith only[m0,w0,un,ie,high.eq,high.w5,q3,q2,q0,g2,q6,q8,j0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with q9|q9
            ·linarith only[m0,m9,w0,un,high.w5,q3,q0,f9,q6,q7,q9]
            ·linarith only[m0,w7,m9,w0,un,high.w5,q3,q2,q0,j0,q9]
          ·rcases step53 b (0) with j0|j0
           ·rcases step53 k (853) with q9|q9
            ·linarith only[m0,w0,un,high.w5,q3,q2,q0,f9,q6,j0,q9]
            ·linarith only[m0,m2,w0,un,high.w5,q3,q2,q0,f9,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (342) with q9|q9
            ·linarith only[m0,m9,w0,un,high.w5,q3,q0,f9,q6,q7,q9]
            ·linarith only[m0,w7,m9,w0,un,high.w5,q3,q2,q0,j0,q9]
    ·linarith only[w7,m2,x0,x1,un,ut,lm,la,high.eq,q3,q0,j2]
    ·rcases step53 w (4096) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (1023) with q4|q4
      ·exfalso;linarith only[w7,w8,w9,h.q.ha,lm,q0,q4]
      ·rcases splitMultiple53 hb0 (by decide) (7) with q5|q5
       ·linarith only[w7,m2,w8,x0,x1,un,ut,la,high.eq,q0,j2,q5]
       ·linarith only[m2,m9,x1,un,ut,q3,q0,j2,q1,q4,q5]
     ·rcases step53 k (2048) with q4|q4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exfalso;linarith only[w8,w9,ay,ie,lm,high.eq,q0,q1,q5]
       ·rcases step53 i (0) with q6|q6
        ·exfalso;linarith only[w8,x0,x1,q1,q4,q6]
        ·rcases step53 w (4097) with q7|q7
         ·linarith only[w7,m9,x1,un,ut,ya,high.eq,q3,q0,j2,q5,q6,q7]
         ·rcases step53 r (2049) with q8|q8
          ·exfalso;linarith only[w8,w9,ie,lm,high.eq,q0,q7,q8]
          ·linarith only[w7,w8,x1,un,ut,high.w5,q0,j2,q4,q6,q8]
      ·rcases step53 r (2050) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (1024) with q6|q6
        ·linarith only[w7,m9,un,ut,lm,high.eq,q3,q0,j2,q1,q4,q6]
        ·linarith only[m2,m9,un,ut,high.w5,q3,q0,j2,q4,q5,q6]
       ·rcases step53 w (4098) with q6|q6
        ·linarith only[w7,m2,m9,un,ut,q3,q0,j2,q4,q5,q6]
        ·linarith only[w7,m2,m9,x1,un,ut,high.w5,q3,q0,j2,q6]
    ·linarith only[w7,m2,x0,x1,un,ut,cm,lm,la,high.eq,q3,j2]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·linarith only[w7,m2,x0,x1,w0,un,cm,hg,high.eq,q3,j6,q2]
   ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
    ·linarith only[m0,w7,m2,m9,w0,un,high.eq,high.w2,q3,j6,q2,q0]
    ·linarith only[w7,m2,m9,x1,w0,un,high.eq,high.w2,q3,j6,q0,j2]
    ·linarith only[w7,m2,m9,x1,w0,un,high.eq,high.w2,q3,j6,q0,j2]
    ·linarith only[w7,m2,m9,x1,w0,un,cm,high.eq,high.w2,q3,j6,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x98
section ProofsLocalPay72PriceProofE6463x494tr1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x494tr1:EvenRules53 256 ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w4:=h.pay.pos;have w8:=h.q.hv.1;have m0:=h.q.hc;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[m0,w8,m9,x1,w4,av,ay,ez,ezr,az,q3,q2,q0]
    ·linarith only[m0,w8,m9,x1,w4,un,yn,ez,ezr,erz,q3,q0]
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q1|q1
     ·linarith only[m0,h.q.he.1,w8,h.q.hr,x1,w4,w0,ut,ay,ez,q3,j4,q1]
     ·linarith only[m0,h.q.hi,m9,w4,w0,re,un,yn,ezr,q3,q0,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·linarith only[m0,w8,m9,w4,w0,ut,ay,ez,erz,q3,j4,q0,q1]
     ·rcases step53 e (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·exfalso;linarith only[q0,q4,q5]
       ·linarith only[m0,w8,h.q.hv.2,m9,x1,w4,w0,ut,ay,q3,j4,q4,q5]
      ·linarith only[m0,w8,m9,w4,w0,ut,ez,erz,q3,q0,q1,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[m0,w8,m9,x1,w4,w0,ut,ay,ez,q3,j4,j9,q0]
    ·linarith only[m0,h.q.he.2,m9,w4,w0,ut,ay,ez,erz,q3,j4,j9,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[m0,w8,m9,x1,w4,w0,ut,ay,ez,q3,j4,j9,q0]
    ·linarith only[m0,w8,m9,w4,w0,ut,ay,ez,erz,q3,j4,j9,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[m0,w8,m9,x1,w4,w0,ut,ay,ez,q3,j4,j9,q0]
    ·linarith only[m0,h.q.he.2,m9,w4,w0,ut,ay,ez,erz,q3,j4,j9,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[m0,w8,m9,x1,w4,w0,ut,ay,ez,q3,j4,j9,q0]
    ·linarith only[m0,m9,x1,w0,ut,ay,ez,erz,q3,j4,j9,f2,q0]
   ·linarith only[m0,w8,m9,x1,w4,w0,ut,ay,ez,q3,j4,j9,f2]
  ·linarith only[m0,w8,h.q.hv.2,m9,h.pay.floor,um,ut,ay,rb,ez,az,hz.hw,q3]
  ·linarith only[m0,h.q.he.2,w8,m9,x1,w4,w0,ut,yn,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,uk,yn,hg,ie,q3]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,yn,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w3:=h.pay.floor;have w4:=h.pay.pos;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m2:=h.q.hi;have m4:=h.q.ha;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q3,j6⟩|⟨q3,j6,g3,f4⟩|⟨q3,j6,g3,f4⟩|⟨q3,j6,g3,f4,y4⟩|⟨q3,j6,g3,f4,y4⟩
  ·rcases h.uCases with q2|⟨q2,j4,j9,f2,y2⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exfalso;linarith only[q3,q2,q0]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·linarith only[w8,w9,m9,x1,w4,un,yn,cm,hg,ie,la,high.eq,q0,q1]
     ·rcases h.bucket hg with q4|⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1⟩
      ·rcases h.cash67 with q5|⟨q5,f0⟩
       ·exfalso;linarith only[q3,q5]
       ·linarith only[m0,h.q.he.1,m2,m9,un,ay,ie,lm,high.eq,high.w5,q0,q1,q4,f0]
      ·linarith only[w8,w9,m9,w4,un,yn,ay,ie,lm,la,high.eq,q0,q4,j1]
      ·linarith only[w8,w9,m9,w4,un,yn,ay,ie,lm,la,high.eq,q0,q4,j1]
      ·linarith only[w8,w9,m9,x1,w4,un,yn,cm,ie,lm,la,high.eq,q0,j1]
   ·rcases h.cash67 with q0|⟨q0,j2⟩
    ·exfalso;linarith only[q3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·exfalso;linarith only[w7,w8,w9,hg,lm,j9,q1]
     ·rcases h.bucket hg with q4|⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[m0,w8,w9,x1,w4,ay,hg,ie,high.eq,q3,q2,j9,j2,q5]
       ·linarith only[m0,h.q.he.1,m9,uv,ay,ie,lm,high.eq,high.w5,q3,q2,j2,q4,q5]
      ·linarith only[w8,m9,x1,w4,ay,ie,lm,high.eq,q3,q2,j9,j2,q4,j1]
      ·linarith only[w8,m9,x1,w4,ay,ie,lm,high.eq,q3,q2,j9,j2,q4,j1]
      ·linarith only[w8,m9,x1,w4,ay,cm,ie,lm,high.eq,q3,q2,j9,j2,j1]
  ·rcases splitGap53 h.q.hp (by decide) (84) with q2|q2
   ·exfalso;linarith only[w7,w8,w9,m4,hg,lm,q2]
   ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
    ·rcases h.vCases with q1|⟨q1,j3,f9,g2,y0,g8⟩
     ·rcases step53 k (170) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[m0,w8,w9,m9,x1,w4,w0,ut,yn,hg,ie,la,high.eq,q5]
       ·exfalso;linarith only[high.eq,j6,q2,q0,q4,q5]
      ·rcases step53 r (170) with q5|q5
       ·exfalso;linarith only[m4,hg,high.eq,j6,q2,q5]
       ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·exfalso;linarith only[w7,m4,hg,high.eq,q4,q6,q7]
         ·rcases step53 p (798) with q8|q8
          ·exfalso;linarith only[w7,w8,w9,high.eq,j6,f4,q0,q6,q7,q8]
          ·linarith only[m0,w7,m9,w0,ut,yn,high.eq,j6,g3,q0,q1,q5,q7,q8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith only[m0,w9,m4,m9,w0,w3,ut,yn,ie,high.eq,q0,q1,q4,q8]
          ·linarith only[m0,m2,w8,m9,w0,ut,ay,ie,high.eq,f4,q0,q6,q7,q8]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith only[m0,w9,m9,w0,w3,ut,ya,ie,high.eq,q0,q1,q4,q7,q8]
          ·linarith only[m0,w9,m9,w0,ut,ay,ie,high.eq,j6,f4,q0,q1,q6,q8]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith only[m0,w9,m9,x1,w4,w0,yn,hg,ie,high.eq,q1,j3,g8,q4]
      ·linarith only[m0,w9,m9,w0,yn,ie,high.eq,high.w2,f4,q0,q1,j3,g8,q4]
    ·linarith only[w9,m4,m9,w4,w0,ut,yn,ie,la,high.eq,high.w2,j6,q0,j2]
    ·rcases splitGap53 h.q.hp (by decide) (255) with q1|q1
     ·exfalso;linarith only[w7,w8,w9,m4,lm,q0,q1]
     ·linarith only[m4,m9,x1,w4,w0,ut,yn,ie,high.eq,high.w2,j6,q0,j2,q1]
    ·linarith only[w8,m9,w4,w0,ut,yn,cm,ie,la,high.eq,high.w2,j6,g3,j2]
  ·rcases h.vCases with q2|⟨q2,j4,j9,f2,y2,y3⟩
   ·rcases step53 b (0) with q0|q0
    ·rcases step53 w (341) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·exfalso;linarith only[w7,m2,w8,h.b0,x1,hg,high.eq,g3,q1,q4]
      ·linarith only[w7,m2,m4,w0,ut,yn,cm,hg,high.eq,f4,q2,q0,q1,q4]
     ·rcases h.bucket hg with q4|⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,f0⟩|q5|⟨q5,f0,g7,f6⟩|⟨q5,f0,g7,f6⟩
       ·exfalso;linarith only[q3,q5]
       ·exfalso;linarith only[w7,lm,high.eq,j6,q2,q1,q4,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[m0,w7,w8,h.b0,x1,w0,w3,ut,ay,hg,high.eq,j6,g3,q6]
        ·linarith only[m0,w7,w0,ut,ay,high.eq,j6,q2,q0,q4,f0,g7,f6,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·exfalso;linarith only[ay,f0,q6]
        ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
         ·exfalso;linarith only[w7,hg,lm,j6,q2,f0,q7]
         ·rcases step53 k (171) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
           ·exfalso;linarith only[w7,w8,w9,h.b0,x1,hg,high.eq,g3,q8,j0]
           ·exfalso;linarith only[w8,w9,high.w5,j6,q4,q7,q8,j0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
           ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
            ·exfalso;linarith only[w7,m2,h.b0,x1,ay,g3,q1,q8,j0,q9]
            ·linarith only[m0,m2,w0,ut,ay,high.eq,j6,q2,q0,q4,f6,q7,j0,q9]
           ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
            ·linarith only[m0,w7,w8,h.b0,x1,w0,w3,ut,ay,hg,high.eq,j6,g3,q9]
            ·rcases splitGap53 h.q.hp (by decide) (104) with j5|j5
             ·rcases step53 k (220) with j7|j7
              ·rcases step53 i (0) with f1|f1
               ·rcases step53 a (61) with f5|f5
                ·rcases step53 r (204) with f7|f7
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with g5|g5
                  ·rcases splitGap53 h.q.hp (by decide) (101) with g0|g0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with f8|f8
                    ·linarith only[m0,w0,ut,ay,high.eq,high.w5,j6,q2,q0,q4,f6,q9,f1,f8]
                    ·linarith only[m0,w0,ut,ya,high.eq,high.w5,q2,q0,q4,f6,q9,f1,g0,f8]
                   ·exfalso;linarith only[m2,ay,high.eq,j6,q2,q4,q9,j7,g5,g0]
                  ·linarith only[m0,w0,ut,high.eq,high.w5,j6,q2,q0,q4,f6,q9,f1,f7,g5]
                 ·exfalso;linarith only[high.eq,q4,q9,j7,f5,f7]
                ·exfalso;linarith only[high.eq,high.w5,j6,q2,q4,q9,j7,f1,f5]
               ·exfalso;linarith only[w7,j6,q2,f1]
              ·rcases step53 w (372) with f1|f1
               ·rcases step53 p (324) with f5|f5
                ·linarith only[m0,w7,w0,ut,ay,hg,high.eq,q2,q0,f6,q9,j7,f1,f5]
                ·rcases step53 a (68) with f7|f7
                 ·linarith only[m0,w7,w0,ut,ay,high.eq,high.w5,j6,q2,q0,q4,f6,j7,f7]
                 ·linarith only[m0,m2,w0,ut,ay,hg,high.eq,q2,q0,j5,j7,f1,f5,f7]
               ·exfalso;linarith only[w7,high.w5,j6,q2,q4,j5,f1]
             ·rcases step53 i (0) with j7|j7
              ·linarith only[m0,w0,w3,ut,ay,high.eq,high.w5,j6,q2,q0,q4,q9,j5,j7]
              ·exfalso;linarith only[w7,j6,q2,j7]
      ·linarith only[m2,x1,w4,w0,ut,yn,lm,la,high.eq,j6,q2,q0,q4,j1]
      ·linarith only[m2,x1,w4,w0,ut,yn,lm,la,high.eq,j6,q2,q0,q4,j1]
      ·linarith only[m2,x1,w4,w0,ut,yn,cm,lm,la,high.eq,j6,q2,q0,j1]
    ·exfalso;linarith only[w7,m9,j6,q2,q0]
   ·exfalso;linarith only[w7,m2,high.w2,g3,q2,j4]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
   ·exfalso;linarith only[w8,ay,ie,lm,high.eq,j6,q2]
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·linarith only[w8,w9,h.b0,x1,w0,ut,ay,cm,hg,ie,high.eq,j6,f4,q0]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·linarith only[m0,w8,w9,m9,w0,ut,ay,ie,lm,high.eq,high.w5,f4,q0,q1]
     ·linarith only[w8,w9,m9,x1,w4,w0,ut,ya,ie,lm,high.eq,q2,q1,j3]
     ·linarith only[w8,w9,m9,x1,w4,w0,ut,ya,ie,lm,high.eq,q2,q1,j3]
     ·linarith only[w8,w9,m9,x1,w4,w0,ut,ya,cm,ie,lm,high.eq,q2,j3]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
   ·exfalso;linarith only[w8,ay,ie,lm,high.eq,j6,q2]
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·linarith only[w7,w8,h.b0,x1,w0,ut,ay,cm,hg,ie,high.eq,j6,f4,q0]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·linarith only[m0,w8,w9,m9,w0,ut,ay,ie,lm,high.eq,high.w5,f4,q0,q1]
     ·linarith only[w8,w9,m9,x1,w4,w0,ut,ya,ie,lm,high.eq,q2,q1,j3]
     ·linarith only[w8,w9,m9,x1,w4,w0,ut,ya,ie,lm,high.eq,q2,q1,j3]
     ·linarith only[w8,w9,m9,x1,w4,w0,ut,ya,cm,ie,lm,high.eq,q2,j3]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x494tr1
section ProofsLocalPay71PriceProofE6463x253p0r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x253p0r0:EvenRules53 64 ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ut,yn,ezr,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,um,ut,ay,rb,az,hz.hw,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,ut,uv,yn,kz,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pole.1,h.pay.floor,ut,av,yn,rb,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w3:=h.pay.floor;have w4:=h.pay.pos;have w6:=h.q.he.1;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m2:=h.q.hi;have m4:=h.q.ha;have x0:=h.b0;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q3,j6⟩|⟨q3,j6,g3,f4⟩|⟨q3,j6,g3,f4⟩|⟨q3,j6,g3,f4,y4⟩|⟨q3,j6,g3,f4,y4⟩
  ·rcases h.uCases with q2|⟨q2,j4,j9,f2,y2⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exfalso;linarith only[q3,q2,q0]
    ·rcases h.cash67 with q1|⟨q1,j3⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
      ·rcases step53 w (85) with q5|q5
       ·rcases step53 k (43) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·exfalso;linarith only[w7,w8,w9,m4,x0,x1,hg,high.eq,q4,q7]
         ·exfalso;linarith only[w8,w9,m4,ie,lm,high.w5,q5,q6,q7]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·exfalso;linarith only[w7,m4,hg,high.eq,q4,q6,q7]
         ·linarith only[m2,m4,un,av,yn,cm,hg,high.eq,q0,j3,q4,q5,q7]
       ·rcases h.bucket hg with q6|⟨q6,y5⟩|⟨q6,y5⟩|⟨q6,y5⟩
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·exfalso;linarith only[w7,w8,w9,x0,x1,q4,q5,q7]
         ·linarith only[m0,w8,un,yn,ie,lm,high.eq,q0,j3,q4,q5,q6,q7]
        ·exfalso;linarith only[w7,w8,w9,m4,lm,q4,q6]
        ·exfalso;linarith only[w7,w8,w9,m4,lm,q4,q6]
        ·exfalso;linarith only[w7,w8,w9,m4,lm,q4,q6]
      ·rcases h.bucket hg with q5|⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[m0,w6,x0,x1,w4,un,av,yn,ya,hg,ie,high.eq,q0,q6]
        ·linarith only[m0,w6,m2,un,ay,ie,lm,high.eq,high.w5,q0,j3,q5,q6]
       ·linarith only[w6,w8,w4,un,yn,ie,lm,high.eq,high.w2,q0,j3,q5,f0]
       ·linarith only[w6,w8,w4,un,yn,ie,lm,high.eq,high.w2,q0,j3,q5,f0]
       ·linarith only[w6,w8,w4,un,yn,cm,ie,lm,high.eq,high.w2,q0,j3,f0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·linarith only[w6,x0,x1,w4,um,uv,ay,cm,hg,ie,high.eq,q3,j9,q0]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·rcases h.cash67 with q4|⟨q4,j1⟩
      ·exfalso;linarith only[q3,q4]
      ·linarith only[m0,w6,uv,ay,ie,lm,high.eq,high.w5,q3,q2,q0,q1,j1]
     ·linarith only[w6,w4,um,uv,ay,ie,lm,high.eq,q3,j6,j9,q1,j3]
     ·linarith only[w6,w4,um,uv,ay,ie,lm,high.eq,q3,j6,j9,q1,j3]
     ·linarith only[w6,w4,um,uv,ay,cm,ie,lm,high.eq,q3,j6,j9,j3]
  ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
   ·rcases step53 r (42) with q0|q0
    ·exfalso;linarith only[w8,w9,m4,hg,lm,high.eq,j6,q0]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·rcases h.vCases with q4|⟨q4,j1,f3,j8,g9,y9⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exfalso;linarith only[w7,w8,w9,m4,x0,x1,hg,high.eq,q2,q5]
       ·linarith only[m0,w8,w9,w0,ut,yn,high.eq,j6,f4,q2,q0,q1,q5]
      ·exfalso;linarith only[w7,w9,hg,high.eq,high.w2,q2,q4,j1]
     ·exfalso;linarith only[w7,w8,w9,m4,lm,q2,q1]
     ·exfalso;linarith only[w7,w8,w9,m4,lm,q2,q1]
     ·exfalso;linarith only[w7,w8,w9,m4,lm,q2,q1]
   ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q1,j3⟩|q1|⟨q1,j3,f9,g2⟩|⟨q1,j3,f9,g2⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (25) with q5|q5
       ·linarith only[m0,w8,m4,x0,x1,w4,w0,ut,yn,hg,ie,high.eq,q4,q5]
       ·linarith only[m0,w6,m2,w4,w0,ut,yn,ie,high.eq,q0,q1,q4,q5]
      ·linarith only[m0,w6,w8,w0,ut,yn,ie,high.eq,f4,q2,q0,q1,q4]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exfalso;linarith only[ay,j3,q4]
      ·rcases step53 k (44) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[m0,w6,m2,x0,x1,w4,w0,ut,hg,ie,high.eq,j3,q4,q6]
        ·exfalso;linarith only[high.eq,j6,q2,q0,q5,q6]
       ·rcases splitGap53 h.q.hp (by decide) (22) with q6|q6
        ·rcases step53 a (2) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exfalso;linarith only[w7,hg,high.eq,j3,q5,q6,q8]
          ·linarith only[m0,w6,w8,w0,ut,ie,high.eq,q2,q0,g2,q4,q7,q8]
         ·rcases h.vCases with q8|⟨q8,o0,t3,t4,t5,t6⟩
          ·rcases step53 r (44) with j0|j0
           ·exfalso;linarith only[hg,high.eq,j6,q2,q7,j0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
            ·rcases splitMultiple53 hb0 (by decide) (2) with j5|j5
             ·exfalso;linarith only[w7,hg,high.eq,q5,q6,q7,j5]
             ·linarith only[m0,w8,w9,w0,ut,ay,high.eq,q0,g2,q6,j0,q9,j5]
            ·rcases splitMultiple53 hb0 (by decide) (2) with j5|j5
             ·exfalso;linarith only[w7,hg,high.eq,q5,q6,q7,j5]
             ·linarith only[m0,w8,w9,w0,ut,high.eq,j6,q0,g2,q6,j0,q9,j5]
          ·exfalso;linarith only[q7,o0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[m0,w8,w4,w0,w3,ut,hg,ie,high.eq,j3,q4,q5,q7]
         ·linarith only[m0,w8,w9,w0,ut,ay,ie,high.eq,j6,q0,g2,q6,q7]
     ·rcases h.vCases with q4|⟨q4,j1,f3,j8,g9,y9⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[m0,w7,w8,w9,x0,x1,w0,w3,ut,ay,hg,high.eq,f9,q5]
       ·linarith only[m0,w7,w9,w0,ut,ay,high.eq,j6,q2,q0,g2,q4,q5]
      ·exfalso;linarith only[j3,j1]
    ·linarith only[w6,w4,w0,ut,av,yn,ie,high.eq,high.w2,j6,f4,q0,j2]
    ·rcases step53 k (129) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (8) with q4|q4
      ·linarith only[w6,w4,w0,ut,av,yn,ie,high.eq,high.w2,j6,q0,j2,q4]
      ·exfalso;linarith only[w8,w9,m4,high.eq,high.w5,j6,q0,q1,q4]
     ·linarith only[w6,w8,w4,w0,ut,yn,ay,ie,high.eq,f4,q0,j2,q1]
    ·linarith only[w6,w4,w0,ut,av,yn,cm,ie,high.eq,high.w2,j6,f4,j2]
  ·rcases h.vCases with q2|⟨q2,j4,j9,f2,y2,y3⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·linarith only[w7,w8,x0,x1,w0,w3,ut,ay,cm,hg,high.eq,j6,g3,q0]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j1⟩|q4|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩
      ·exfalso;linarith only[q3,q4]
      ·linarith only[m0,w7,w0,ut,yn,lm,high.eq,j6,f4,q2,q0,q1,q4]
      ·linarith only[m0,w7,w0,ut,ay,high.eq,j6,q2,q0,q1,j1,f3,j8]
      ·rcases step53 i (0) with q5|q5
       ·rcases step53 a (18) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (25) with q8|q8
          ·linarith only[m0,w0,ut,ay,high.eq,high.w5,j6,q2,q0,q1,j8,q5,q8]
          ·linarith only[m0,m2,w0,ut,ay,high.eq,j6,q2,q0,q1,j8,q7,q8]
         ·rcases step53 w (93) with q8|q8
          ·linarith only[m0,w7,w0,ut,ya,hg,high.eq,q2,q0,j8,q5,q7,q8]
          ·exfalso;linarith only[high.eq,high.w5,j6,q2,q1,q5,q6,q8]
        ·rcases step53 p (52) with q7|q7
         ·exfalso;linarith only[w3,high.eq,high.w5,j6,q2,q0,q1,q5,q6,q7]
         ·rcases step53 k (55) with q8|q8
          ·exfalso;linarith only[high.eq,high.w5,j6,q2,q0,q1,q5,q6,q8]
          ·rcases step53 a (19) with j0|j0
           ·linarith only[m0,w0,w3,ut,ay,high.eq,high.w5,q2,q1,j8,q5,q8,j0]
           ·linarith only[m0,w0,w3,ut,ay,high.eq,high.w5,j6,q2,q1,q5,q8,j0]
       ·exfalso;linarith only[w7,j6,q2,q5]
     ·linarith only[m2,m4,w4,w0,ut,yn,lm,high.eq,j6,f4,q2,q1,j3]
     ·linarith only[m2,m4,w4,w0,ut,yn,lm,high.eq,j6,f4,q2,q1,j3]
     ·linarith only[m2,w4,w0,ut,yn,ya,cm,lm,high.eq,j6,f4,q2,j3]
   ·exfalso;linarith only[w7,m2,high.w2,g3,q2,j4]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
   ·exfalso;linarith only[w8,ay,ie,lm,high.eq,j6,q2]
   ·rcases step53 k (43) with q0|q0
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·exfalso;linarith only[w8,w9,x0,x1,hg,ie,high.eq,j6,q0,q1]
     ·exfalso;linarith only[w8,w9,x0,x1,ya,ie,lm,high.w5,q2,q0,q1]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exfalso;linarith only[w6,ay,hg,high.eq,j6,q0,q4,q5]
       ·linarith only[m0,w8,w9,w0,ut,ay,ie,lm,high.eq,f4,q1,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q5|q5
       ·rcases step53 r (44) with q6|q6
        ·exfalso;linarith only[w8,w9,ya,hg,ie,lm,q4,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·exfalso;linarith only[hg,high.eq,j6,q0,q5,q7]
         ·linarith only[m0,w8,w9,w0,ut,ay,high.eq,high.w5,f4,q1,q5,q6,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[m0,w7,w8,x0,x1,w0,ut,ay,hg,ie,high.eq,j6,f4,q6]
        ·linarith only[m0,w6,w8,w0,ut,ay,ie,high.eq,high.w5,f4,q1,q5,q6]
     ·linarith only[w6,w8,w4,w0,ut,ya,ie,lm,high.eq,f4,q2,q1,j3]
     ·linarith only[w6,w8,w4,w0,ut,ya,ie,lm,high.eq,f4,q2,q1,j3]
     ·linarith only[w6,w8,w4,w0,ut,ya,cm,ie,lm,high.eq,f4,q2,j3]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
   ·exfalso;linarith only[w8,ay,ie,lm,high.eq,j6,q2]
   ·rcases step53 k (43) with q0|q0
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·exfalso;linarith only[w8,w9,x0,x1,hg,ie,high.eq,j6,q0,q1]
     ·exfalso;linarith only[w8,w9,x0,x1,ya,ie,lm,high.w5,q2,q0,q1]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exfalso;linarith only[w6,ay,hg,high.eq,j6,q0,q4,q5]
       ·linarith only[m0,w8,w9,w0,ut,ay,ie,lm,high.eq,f4,q1,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q5|q5
       ·rcases step53 r (44) with q6|q6
        ·exfalso;linarith only[w8,w9,ya,hg,ie,lm,q4,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·exfalso;linarith only[hg,high.eq,j6,q0,q5,q7]
         ·linarith only[m0,w8,w9,w0,ut,ay,high.eq,high.w5,f4,q1,q5,q6,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[m0,w7,w8,x0,x1,w0,ut,ay,hg,ie,high.eq,j6,f4,q6]
        ·linarith only[m0,w6,w8,w0,ut,ay,ie,high.eq,high.w5,f4,q1,q5,q6]
     ·linarith only[w6,w8,w4,w0,ut,ya,ie,lm,high.eq,f4,q2,q1,j3]
     ·linarith only[w6,w8,w4,w0,ut,ya,ie,lm,high.eq,f4,q2,q1,j3]
     ·linarith only[w6,w8,w4,w0,ut,ya,cm,ie,lm,high.eq,f4,q2,j3]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x253p0r0
section ProofsLocalPay71PriceProofE6463x267y2r7
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x267y2r7:EvenRules53 64 ⟨29360033351,21861400136,-24320391232,9081065351,10732944430,-19814009381,-11847722608,557389189,3881435836,30000000120,335497361,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w4:=h.pay.pos;have w7:=h.q.he.2;have w8:=h.q.hv.1;have m0:=h.q.hc;have m2:=h.q.hi;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩
   ·linarith only[m0,m2,w8,m9,x1,w4,yn,ay,ezr,erz,az,q3,q2]
   ·rcases step53 w (0) with q0|q0
    ·linarith only[m0,m2,w8,m9,x1,w4,w0,ut,yn,erz,q3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[m0,w8,x1,w4,w0,ut,ay,ez,erz,q3,j4,q0,q1]
     ·linarith only[m0,m2,w8,m9,x1,w4,w0,ut,ay,erz,q3,j4,q1]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exfalso;linarith only[w7,q3,j4,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·linarith only[m0,m2,m9,x1,w4,w0,ut,ay,ez,az,q3,q0,q1]
     ·linarith only[m0,w7,m2,w8,m9,x1,w4,w0,ut,q3,q0,q1]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exfalso;linarith only[w7,q3,j4,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·linarith only[m0,m2,m9,x1,w4,w0,ut,ay,erz,az,q3,q0,q1]
     ·linarith only[m0,w7,m2,w8,m9,x1,w4,w0,ut,erz,q3,q1]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exfalso;linarith only[w7,q3,j4,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·linarith only[m0,m2,m9,x1,w4,w0,ut,ay,erz,az,q3,q0,q1]
     ·linarith only[m0,w7,m2,w8,m9,x1,w4,w0,ut,erz,q3,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·exfalso;linarith only[w7,q3,j4,j9,q4]
      ·linarith only[m0,m9,x1,w4,w0,ut,ay,az,q3,j4,f2,q1,q4]
     ·linarith only[m0,m2,m9,x1,w0,ut,ay,ez,az,q3,f2,q0,q1]
    ·linarith only[m0,w7,m2,w8,m9,x1,w4,w0,ut,ya,erz,j4,q0]
   ·linarith only[m0,w8,m9,x1,w0,ut,ay,ez,erz,q3,j4,j9,f2]
  ·linarith only[m0,w8,m9,x1,w0,h.pay.floor,ut,ay,ez,erz,az,hz.hw,q3]
  ·linarith only[m0,w7,m2,w8,m9,x1,w4,w0,uk,yn,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w3:=h.pay.floor;have w4:=h.pay.pos;have w6:=h.q.he.1;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m2:=h.q.hi;have m4:=h.q.ha;have m9:=h.bi;have x0:=h.b0;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
  ·rcases step53 r (42) with q2|q2
   ·exfalso;linarith only[w8,w9,m4,hg,ie,lm,q2]
   ·rcases h.vCases with q0|⟨q0,j2,g4,g1,y1,o1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·exfalso;linarith only[w7,w8,w9,m4,x0,x1,hg,high.eq,q3,q1]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j1⟩|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8,g9⟩|⟨q4,j1,f3,j8,g9⟩
      ·rcases h.cash67 with q5|⟨q5,f0⟩
       ·exfalso;linarith only[q4,q5]
       ·linarith only[w7,w8,w9,m9,w3,un,yn,cm,lm,high.eq,high.w2,q3,q1,f0]
      ·rcases h.bucket hg with q5|⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0⟩
       ·linarith only[m0,m9,w0,ut,yn,high.eq,q3,q2,q0,q1,j1,f3,j8,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
      ·rcases h.bucket hg with q5|⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0⟩
       ·linarith only[m0,w7,m9,w0,ut,yn,lm,high.eq,q3,q0,q1,j1,j8,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
      ·exfalso;linarith only[w8,w9,hg,ie,lm,high.eq,q3,j1]
      ·exfalso;linarith only[w8,w9,hg,ie,lm,high.eq,q3,j1]
    ·exfalso;linarith only[w7,w9,hg,high.eq,high.w2,q3,q0,j2]
  ·rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (25) with q1|q1
     ·rcases step53 k (37) with q4|q4
      ·linarith only[m0,w8,w9,x0,x1,w4,un,ut,yn,hg,ie,la,high.eq,q4]
      ·linarith only[m0,w8,m4,x0,w4,w0,av,yn,hg,la,high.eq,q0,q1,q4]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j1⟩|q4|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩
      ·rcases h.uCases with q5|⟨q5,f0,g7,f6,y8⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
        ·exfalso;linarith only[q4,q5,q6]
        ·rcases step53 k (38) with q7|q7
         ·linarith only[m0,w6,w8,x0,x1,w4,un,yn,hg,ie,q1,q6,q7]
         ·linarith only[m0,m2,m9,x1,w4,un,ay,ie,high.eq,q2,q0,q1,q6,q7]
       ·linarith only[m0,w6,m2,w8,x0,x1,w4,um,ay,hg,high.eq,q0,q4,g7]
      ·rcases step53 k (38) with q5|q5
       ·linarith only[m0,w6,w8,x0,x1,w4,un,ut,yn,hg,ie,q1,q5]
       ·linarith only[m0,m2,m9,w4,w0,ut,yn,ie,high.eq,q2,q0,q1,q4,q5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exfalso;linarith only[ay,j1,q5]
       ·rcases step53 r (52) with q6|q6
        ·exfalso;linarith only[w8,x0,x1,hg,ie,high.eq,q0,q1,j1,q6]
        ·linarith only[m0,w6,m2,w8,m9,x1,w4,w0,ut,hg,q0,q5,q6]
      ·linarith only[m0,w7,w8,x0,x1,w0,w3,ut,ay,hg,ie,high.eq,q0,f3]
    ·rcases h.vCases with q1|⟨q1,j3,f9,g2,y0,g8⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j1⟩|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8,g9⟩|⟨q4,j1,f3,j8,g9⟩
      ·rcases h.cash67 with q5|⟨q5,f0⟩
       ·exfalso;linarith only[q4,q5]
       ·linarith only[m0,w6,m9,w3,un,ay,ie,lm,high.eq,high.w5,q2,q0,q1,f0]
      ·linarith only[m0,w6,m2,m9,w0,ut,ay,high.eq,q3,q2,q0,q1,j1,j8]
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,f0⟩|q5|⟨q5,f0,g7,f6⟩|⟨q5,f0,g7,f6⟩
       ·exfalso;linarith only[q4,q5]
       ·exfalso;linarith only[m2,high.eq,q3,q2,q1,j1,f3,q5]
       ·linarith only[m0,m2,m9,w0,ut,ay,high.eq,q3,q2,q0,q1,j1,g7,f6]
       ·rcases step53 a (18) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (25) with q8|q8
          ·rcases step53 a (14) with j0|j0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with q9|q9
            ·rcases splitGap53 h.q.hp (by decide) (24) with j5|j5
             ·rcases step53 k (54) with j7|j7
              ·rcases step53 b (0) with f1|f1
               ·rcases step53 a (7) with f5|f5
                ·rcases step53 r (46) with f7|f7
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with g5|g5
                  ·rcases splitGap53 h.q.hp (by decide) (22) with g0|g0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f8|f8
                    ·exfalso;linarith only[m2,ay,high.eq,q3,q2,q0,q1,j1,j7,f8]
                    ·rcases step53 k (53) with g6|g6
                     ·exfalso;linarith only[w7,high.w5,q3,q2,q0,q1,j1,g6]
                     ·linarith only[m0,m2,w0,ut,ya,high.eq,high.w5,q2,q1,f6,f1,g0,f8,g6]
                   ·exfalso;linarith only[m2,ay,high.eq,q2,q0,q1,j1,j7,g5,g0]
                  ·rcases step53 p (141) with g0|g0
                   ·rcases splitGap53 h.q.hp (by decide) (22) with f8|f8
                    ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,q1,j1,g5,f8]
                    ·exfalso;linarith only[m2,q1,j1,f7,f8]
                   ·rcases splitGap53 h.q.hp (by decide) (22) with f8|f8
                    ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,q1,j1,g5,f8]
                    ·exfalso;linarith only[m2,q1,j1,f7,f8]
                 ·exfalso;linarith only[high.eq,q2,q0,j7,f5,f7]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with f7|f7
                 ·exfalso;linarith only[ay,f5,f7]
                 ·rcases step53 e (0) with g5|g5
                  ·exfalso;linarith only[m2,q1,j1,g5]
                  ·rcases step53 i (0) with g0|g0
                   ·exfalso;linarith only[high.eq,high.w5,q2,q0,j7,f5,g5,g0]
                   ·exfalso;linarith only[w7,q1,j1,g0]
               ·exfalso;linarith only[w7,m9,q1,j1,f1]
              ·linarith only[m0,m2,m9,w0,ut,ay,high.eq,high.w5,q2,q1,j1,f6,j5,j7]
             ·linarith only[m0,m2,m9,w0,ut,ay,high.eq,q2,q0,q1,j1,f6,q9,j5]
            ·rcases step53 r (50) with j5|j5
             ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,q1,j1,q9,j5]
             ·linarith only[m0,m2,m9,w0,ut,high.eq,q2,q0,q1,f6,q8,j0,q9,j5]
           ·rcases step53 k (54) with q9|q9
            ·exfalso;linarith only[w7,high.eq,high.w5,q2,q0,q1,j1,j0,q9]
            ·rcases step53 p (74) with j5|j5
             ·rcases step53 a (15) with j7|j7
              ·linarith only[m0,w7,m9,w0,ut,ay,high.eq,high.w5,q2,q1,f6,q9,j5,j7]
              ·exfalso;linarith only[w7,hg,high.eq,high.w5,q1,j1,q8,j7]
             ·rcases step53 b (0) with j7|j7
              ·linarith only[m0,m2,w0,ut,ay,hg,high.eq,high.w5,q1,q8,j0,q9,j5,j7]
              ·exfalso;linarith only[w7,m9,q1,j1,j7]
          ·linarith only[m0,m2,m9,w0,ut,ay,high.eq,q2,q0,q1,j1,f6,q7,q8]
         ·rcases step53 w (93) with q8|q8
          ·linarith only[m0,m2,m9,w0,ut,ya,hg,high.eq,q0,q1,j1,f6,q7,q8]
          ·exfalso;linarith only[w7,high.eq,high.w5,q2,q1,j1,q6,q8]
        ·rcases step53 b (0) with q7|q7
         ·rcases step53 p (52) with q8|q8
          ·rcases step53 e (0) with j0|j0
           ·exfalso;linarith only[m2,q1,j1,j0]
           ·rcases step53 i (0) with q9|q9
            ·exfalso;linarith only[w3,high.eq,high.w5,q2,q0,q6,q8,j0,q9]
            ·exfalso;linarith only[w7,q1,j1,q9]
          ·rcases step53 e (0) with j0|j0
           ·exfalso;linarith only[m2,q1,j1,j0]
           ·linarith only[m0,w0,w3,ut,ay,high.eq,high.w5,q2,q0,q1,q6,q7,q8,j0]
         ·exfalso;linarith only[w7,m9,q1,j1,q7]
      ·linarith only[m0,w6,m9,w0,ut,ay,ie,lm,high.eq,high.w5,q2,q0,q1,j8]
      ·linarith only[m0,w6,m9,w0,ut,ay,ie,lm,high.eq,high.w5,q2,q0,q1,j8]
     ·linarith only[m0,m2,m9,w0,w3,yn,ie,high.eq,q3,q2,q0,q1,j3,g8]
   ·linarith only[w6,m2,m4,m9,x1,w4,w0,av,yn,ie,lm,high.eq,q2,j4]
   ·linarith only[w6,m2,m4,m9,x1,w4,w0,av,yn,ie,lm,high.eq,q2,j4]
   ·linarith only[w6,m2,w8,m9,x1,w4,w0,ut,yn,cm,lm,high.eq,high.w2,j4]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x267y2r7
section ProofsLocalPay71PriceProofE6463x177y0r3
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x177y0r3:EvenRules53 256 ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w4:=h.pay.pos;have w7:=h.q.he.2;have w8:=h.q.hv.1;have m0:=h.q.hc;have m2:=h.q.hi;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩
   ·linarith only[m0,m2,w8,m9,x1,w4,un,yn,ay,erz,az,q3,q2]
   ·rcases step53 w (0) with q0|q0
    ·linarith only[m0,m2,w8,m9,w4,w0,un,yn,erz,kz,q3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[m0,w8,x1,w4,w0,un,ay,ez,erz,kz,j4,q0,q1]
     ·linarith only[m0,m2,w8,m9,x1,w4,w0,un,ay,erz,q3,j4,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·exfalso;linarith only[w7,q3,j4,j9,q4]
      ·linarith only[m0,m2,h.b0,x1,w4,w0,un,ay,az,q3,j4,q1,q4]
     ·linarith only[m0,m2,m9,x1,w4,w0,un,ay,ez,az,q3,q0,q1]
    ·linarith only[m0,w7,m2,w8,h.b0,x1,w4,w0,un,ya,q3,j4,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·exfalso;linarith only[w7,q3,j4,j9,q4]
      ·linarith only[m0,m2,h.b0,x1,w4,w0,un,ay,az,q3,j4,q1,q4]
     ·linarith only[m0,m2,m9,x1,w4,w0,un,ay,ez,az,q3,q0,q1]
    ·linarith only[m0,w7,m2,w8,m9,x1,w4,w0,un,erz,q3,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·exfalso;linarith only[w7,q3,j4,j9,q4]
      ·linarith only[m0,m2,h.b0,x1,w4,w0,un,ay,az,q3,j4,q1,q4]
     ·linarith only[m0,m2,m9,x1,w4,w0,un,ay,ez,az,q3,q0,q1]
    ·linarith only[m0,w7,m2,w8,m9,x1,w4,w0,un,erz,q3,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·linarith only[m0,w8,m9,w4,w0,un,ay,erz,az,q3,j4,f2,q0]
    ·linarith only[m0,w7,m2,w8,h.b0,x1,w4,w0,un,ya,erz,j4,q0]
   ·linarith only[m0,w7,w8,h.b0,x1,w0,un,ay,ez,erz,q3,j4,f2]
  ·linarith only[m0,h.q.he.1,w8,h.q.hv.2,m9,x1,w0,h.pay.floor,un,ay,erz,az,q3]
  ·linarith only[m0,w7,m2,w8,h.b0,x1,w4,w0,un,yn,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w4:=h.pay.pos;have w6:=h.q.he.1;have w7:=h.q.he.2;have w8:=h.q.hv.1;have m0:=h.q.hc;have m2:=h.q.hi;have m9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases splitGap53 h.q.hp (by decide) (102) with q2|q2
   ·rcases step53 r (204) with q0|q0
    ·exfalso;linarith only[w8,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q0]
    ·linarith only[w8,h.b0,h.so,w4,un,ut,yn,cm,hg,la,high.eq,q3,q2,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
    ·linarith only[w6,m2,w8,h.b0,h.so,w4,w0,un,ay,cm,high.eq,q3,q2,q0]
    ·linarith only[w6,m2,w8,h.b0,h.so,w4,w0,un,cm,hg,q3,q2,q0]
  ·rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q0,j2⟩|⟨q0,j2,g4,g1⟩|⟨q0,j2,g4,g1⟩|⟨q0,j2,g4,g1,y1⟩|⟨q0,j2,g4,g1,y1⟩
    ·linarith only[m0,w6,m2,m9,un,ay,ie,lm,high.eq,high.w5,q3,q2,q0,j2]
    ·linarith only[m0,m2,m9,w0,un,yn,ay,ie,high.eq,high.w2,q3,q2,j2,g1]
    ·rcases h.vCases with q1|⟨q1,j3,f9,g2,y0,g8⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j1⟩|q4|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[m0,m2,m9,w0,un,yn,lm,high.eq,q3,q2,j2,g1,q1,q4]
      ·linarith only[m0,m2,m9,w0,un,ay,high.eq,q3,q2,j2,q1,j1,f3,j8]
      ·rcases splitGap53 h.q.hp (by decide) (104) with q5|q5
       ·rcases step53 a (68) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (103) with q8|q8
          ·rcases step53 k (220) with j0|j0
           ·rcases step53 a (61) with q9|q9
            ·rcases step53 r (204) with j5|j5
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with j7|j7
              ·rcases splitGap53 h.q.hp (by decide) (101) with f1|f1
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with f5|f5
                ·rcases step53 k (219) with f7|f7
                 ·rcases splitGap53 h.q.hp (by decide) (99) with g5|g5
                  ·rcases step53 a (50) with g0|g0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with f8|f8
                    ·rcases splitGap53 h.q.hp (by decide) (98) with g6|g6
                     ·rcases step53 k (218) with y6|y6
                      ·rcases step53 a (43) with y7|y7
                       ·linarith only[m0,m2,m9,w0,un,ay,high.eq,high.w5,q3,q2,j2,q1,j8,y7]
                       ·linarith only[m0,m9,w0,un,ay,high.eq,high.w5,q3,q2,j2,q1,j8,y6,y7]
                      ·linarith only[m0,m2,m9,w0,un,ay,high.eq,high.w5,q2,j2,q1,j8,g6,y6]
                     ·exfalso;linarith only[m2,ay,high.eq,q3,q2,j2,q1,f7,f8,g6]
                    ·rcases step53 r (198) with g6|g6
                     ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,j2,q1,f8,g6]
                     ·exfalso;linarith only[high.eq,q3,q2,f7,g0,g6]
                   ·rcases step53 k (218) with f8|f8
                    ·exfalso;linarith only[w7,high.eq,high.w5,q3,q2,j2,q1,g0,f8]
                    ·linarith only[m0,m2,m9,w0,un,ay,high.eq,high.w5,q2,q1,j8,g5,g0,f8]
                  ·rcases step53 p (418) with g0|g0
                   ·rcases step53 b (0) with f8|f8
                    ·rcases step53 i (0) with g6|g6
                     ·exfalso;linarith only[high.eq,high.w5,q3,q2,j2,q1,j8,f7,g0,g6]
                     ·exfalso;linarith only[w7,j2,q1,g6]
                    ·exfalso;linarith only[w7,m9,j2,q1,f8]
                   ·rcases step53 b (0) with f8|f8
                    ·linarith only[m0,w0,un,ay,high.eq,high.w5,q3,q2,j2,q1,f7,g5,g0,f8]
                    ·exfalso;linarith only[w7,m9,j2,q1,f8]
                 ·linarith only[m0,m2,m9,w0,un,ay,high.eq,high.w5,q2,j2,q1,j8,f5,f7]
                ·rcases step53 k (219) with f7|f7
                 ·exfalso;linarith only[w7,ya,high.eq,high.w5,q3,q2,j2,q1,f5,f7]
                 ·linarith only[m0,m2,m9,w0,un,ya,high.eq,high.w5,q2,q1,j8,f1,f5,f7]
               ·exfalso;linarith only[m2,ay,high.eq,q3,q2,j2,q1,j0,j7,f1]
              ·rcases step53 p (391) with f1|f1
               ·rcases splitGap53 h.q.hp (by decide) (101) with f5|f5
                ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,j2,q1,j7,f5]
                ·exfalso;linarith only[m2,j2,q1,j5,f5]
               ·rcases splitGap53 h.q.hp (by decide) (101) with f5|f5
                ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,j2,q1,j7,f5]
                ·exfalso;linarith only[m2,j2,q1,j5,f5]
             ·exfalso;linarith only[high.eq,q3,q2,j0,q9,j5]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with j5|j5
             ·exfalso;linarith only[ay,q9,j5]
             ·rcases step53 e (0) with j7|j7
              ·exfalso;linarith only[m2,j2,q1,j7]
              ·rcases step53 b (0) with f1|f1
               ·rcases step53 i (0) with f5|f5
                ·exfalso;linarith only[high.eq,high.w5,q3,q2,j0,q9,j7,f5]
                ·exfalso;linarith only[w7,j2,q1,f5]
               ·exfalso;linarith only[w7,m9,j2,q1,f1]
           ·linarith only[m0,m2,m9,w0,un,ay,high.eq,high.w5,q2,j2,q1,j8,q8,j0]
          ·linarith only[m0,m2,m9,w0,un,ay,high.eq,q3,q2,j2,q1,j8,q7,q8]
         ·rcases step53 r (208) with q8|q8
          ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,j2,q1,q7,q8]
          ·linarith only[m0,m2,m9,w0,un,high.eq,q3,q2,q1,j8,q5,q6,q7,q8]
        ·rcases step53 k (220) with q7|q7
         ·exfalso;linarith only[w7,high.eq,high.w5,q3,q2,j2,q1,q6,q7]
         ·rcases step53 p (324) with q8|q8
          ·linarith only[m0,w7,m9,w0,un,ay,high.eq,high.w5,q2,q1,j8,q5,q7,q8]
          ·linarith only[m0,m2,m9,w0,un,ay,hg,high.eq,high.w5,q1,q5,q6,q7,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with q6|q6
        ·linarith only[m0,m2,m9,w0,un,ay,high.eq,q3,q2,j2,q1,j8,q5,q6]
        ·rcases step53 p (314) with q7|q7
         ·rcases step53 w (373) with q8|q8
          ·exfalso;linarith only[w7,hg,high.eq,q3,j2,q1,j8,q5,q7,q8]
          ·rcases splitGap53 h.q.hp (by decide) (105) with j0|j0
           ·rcases step53 b (0) with q9|q9
            ·linarith only[m0,w0,h.pay.floor,un,high.eq,high.w5,q3,q2,j2,q1,q6,q8,j0,q9]
            ·exfalso;linarith only[w7,m9,j2,q1,q9]
           ·linarith only[m0,m9,w0,h.pay.floor,un,ay,high.eq,high.w5,q3,q2,j2,q1,q7,j0]
         ·rcases step53 w (373) with q8|q8
          ·linarith only[m0,m2,m9,w0,un,ya,hg,high.eq,q3,j2,q1,j8,q6,q8]
          ·rcases splitGap53 h.q.hp (by decide) (105) with j0|j0
           ·linarith only[m0,m9,w0,un,high.w5,q3,q2,j2,q1,q6,q7,q8,j0]
           ·linarith only[m0,m2,m9,w0,un,ay,high.eq,high.w5,q3,q2,j2,q1,q7,j0]
     ·exfalso;linarith only[w7,m2,high.w2,g4,q1,j3]
    ·linarith only[m0,w6,m2,m9,w0,un,ay,ie,lm,high.eq,high.w5,q3,q2,g1]
    ·linarith only[m0,w6,m2,m9,w0,un,ay,ie,lm,high.eq,high.w5,q3,q2,g1]
   ·linarith only[w6,m2,h.b0,h.so,w4,w0,un,yn,lm,la,high.eq,high.w2,q2,j4]
   ·linarith only[w6,m2,h.b0,h.so,w4,w0,un,yn,lm,la,high.eq,high.w2,q2,j4]
   ·linarith only[w6,m2,w8,h.b0,h.so,w4,w0,un,yn,cm,lm,high.eq,high.w2,j4]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x177y0r3
section ProofsLocalPay71PriceProofE6463x268p0r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x268p0r0:EvenRules53 64 ⟨20000003000,18650683194,-19999997000,8072458030,8290186445,-16362644074,-9687214806,698514281,3011785538,16362644194,209426907,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w4:=h.pay.pos;have w7:=h.q.he.2;have w8:=h.q.hv.1;have m0:=h.q.hc;have m2:=h.q.hi;have x0:=h.b0;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩|⟨q2,j4,j9,f2⟩
   ·linarith only[m0,m2,w8,h.bi,x1,w4,yn,ay,ezr,erz,az,q3,q2]
   ·rcases step53 w (0) with q0|q0
    ·linarith only[m0,m2,w8,h.bi,x1,w4,w0,un,yn,ezr,q3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[m0,w8,x1,w4,w0,ut,ay,ez,erz,kz,j4,q0,q1]
     ·linarith only[m0,w7,m2,w8,x1,w4,w0,ut,ay,erz,q3,j4,q1]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exfalso;linarith only[w7,q3,j4,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·linarith only[m0,m2,x0,x1,w4,w0,ut,ay,ez,az,q3,q0,q1]
     ·linarith only[m0,w7,m2,w8,x0,x1,w4,w0,ut,q3,q0,q1]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exfalso;linarith only[w7,q3,j4,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·linarith only[m0,m2,h.bi,x1,w4,w0,ut,ay,erz,az,q3,q0,q1]
     ·linarith only[m0,w7,m2,w8,x0,x1,w4,w0,ut,erz,q3,q1]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exfalso;linarith only[w7,q3,j4,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·linarith only[m0,m2,x0,x1,w4,w0,ut,ay,ez,az,q3,q0,q1]
     ·linarith only[m0,w7,m2,w8,x0,x1,w4,w0,ut,q3,q0,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 w (1) with q1|q1
     ·linarith only[m0,w7,w8,h.bi,w0,ut,ay,ez,erz,j4,j9,f2,q1]
     ·linarith only[m0,w8,x0,x1,w4,w0,ut,ay,ez,q3,j9,q0,q1]
    ·linarith only[m0,w7,m2,w8,x0,x1,w4,w0,ut,ya,erz,j4,q0]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[m0,w8,x0,x1,w4,w0,ut,ay,ez,q3,j4,j9,q0]
    ·linarith only[m0,w7,w8,x0,x1,w0,ut,ay,ez,erz,j4,f2,q0]
  ·linarith only[m0,h.q.he.1,w8,h.bi,x1,w0,h.pay.floor,ut,ay,ez,erz,az,q3]
  ·linarith only[m0,w7,w8,x0,x1,w4,w0,uk,yn,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q2|⟨q2,j4,j9,f2,y2,y3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,yn,hg,hw,q2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hg,ie,q3,q2,j9,f2,y3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ay,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w4:=h.pay.pos;have w6:=h.q.he.1;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m2:=h.q.hi;have m4:=h.q.ha;have m9:=h.bi;have x0:=h.b0;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
  ·rcases step53 r (42) with q2|q2
   ·exfalso;linarith only[w8,w9,m4,hg,ie,lm,q2]
   ·rcases h.vCases with q0|⟨q0,j2,g4,g1,y1,o1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·exfalso;linarith only[w7,w8,w9,m4,x0,x1,hg,high.eq,q3,q1]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j1⟩|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8,g9⟩|⟨q4,j1,f3,j8,g9⟩
      ·rcases h.cash67 with q5|⟨q5,f0⟩
       ·exfalso;linarith only[q4,q5]
       ·linarith only[w7,w8,w9,m9,un,yn,cm,lm,high.eq,high.w2,q3,q1,q4,f0]
      ·rcases h.bucket hg with q5|⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0⟩
       ·linarith only[m0,m9,w0,ut,yn,high.eq,q3,q2,q0,q1,j1,f3,j8,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
      ·rcases h.bucket hg with q5|⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0⟩
       ·rcases step53 b (0) with q6|q6
        ·rcases step53 i (0) with q7|q7
         ·linarith only[m0,w7,w0,ut,yn,lm,high.eq,q3,q0,q1,j8,q5,q6,q7]
         ·exfalso;linarith only[w7,q0,j1,q7]
        ·exfalso;linarith only[w7,m9,q0,j1,q6]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
       ·exfalso;linarith only[w7,w8,w9,m4,lm,q3,q5]
      ·exfalso;linarith only[w8,w9,hg,ie,lm,high.eq,q3,j1]
      ·exfalso;linarith only[w8,w9,hg,ie,lm,high.eq,q3,j1]
    ·exfalso;linarith only[w7,w9,hg,high.eq,high.w2,q3,q0,j2]
  ·rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·rcases step53 w (77) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (25) with q4|q4
      ·rcases step53 i (0) with q5|q5
       ·exfalso;linarith only[w7,w8,m4,x0,hg,la,high.eq,q0,q4,q5]
       ·rcases splitMultiple53 hb0 (by decide) (1) with q6|q6
        ·exfalso;linarith only[w7,w8,w9,m4,x0,x1,hg,high.eq,q4,q6]
        ·linarith only[m0,w9,m4,m9,w4,w0,av,yn,hg,ie,high.eq,q1,q5,q6]
      ·rcases step53 k (38) with q5|q5
       ·linarith only[m0,w8,x0,x1,w4,un,ut,yn,ay,ie,high.eq,q2,q4,q5]
       ·rcases h.vCases with q6|⟨q6,y5,t7,t8,t9,o2⟩
        ·linarith only[m0,w6,m2,m9,w4,w0,ut,yn,hg,q0,q1,q5,q6]
        ·linarith only[m0,m2,x0,x1,w4,w0,yn,ie,high.eq,q2,q4,q6,y5,o2]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j1⟩|q4|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩
      ·rcases h.uCases with q5|⟨q5,f0,g7,f6,y8⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
        ·exfalso;linarith only[q4,q5,q6]
        ·rcases step53 k (37) with q7|q7
         ·exfalso;linarith only[w8,w9,x0,x1,q1,q7]
         ·linarith only[m0,w8,x0,x1,w4,un,ay,ie,high.eq,q2,q0,q1,q6,q7]
       ·linarith only[m0,w8,w9,x0,x1,w4,um,ay,hg,ie,high.eq,q0,q4,g7]
      ·exfalso;linarith only[w8,w9,x0,x1,high.eq,q2,q0,q1,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exfalso;linarith only[ay,j1,q5]
       ·rcases splitGap53 h.q.hp (by decide) (25) with q6|q6
        ·exfalso;linarith only[w7,w8,w9,x0,x1,hg,high.eq,q0,j1,q6]
        ·rcases step53 k (38) with q7|q7
         ·linarith only[m0,w8,x0,x1,w4,w0,ut,ay,ie,high.eq,q2,q5,q6,q7]
         ·linarith only[m0,w6,m2,x0,x1,w4,w0,ut,hg,q0,q1,q5,q7]
      ·linarith only[m0,w7,w8,w9,x0,x1,w0,h.pay.floor,ut,ay,hg,high.eq,q0,f3]
    ·rcases h.vCases with q1|⟨q1,j3,f9,g2,y0,g8⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j1⟩|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8⟩|⟨q4,j1,f3,j8,g9⟩|⟨q4,j1,f3,j8,g9⟩
      ·rcases h.cash67 with q5|⟨q5,f0⟩
       ·exfalso;linarith only[q4,q5]
       ·linarith only[m0,w6,m9,un,ay,lm,high.eq,high.w5,q2,q0,q1,q4,j1,f0]
      ·linarith only[m0,m2,m9,w0,ut,ay,high.eq,q3,q2,q0,q1,j1,f3,j8]
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,f0⟩|q5|⟨q5,f0,g7,f6⟩|⟨q5,f0,g7,f6⟩
       ·exfalso;linarith only[q4,q5]
       ·exfalso;linarith only[m2,high.eq,q3,q2,q1,j1,f3,q5]
       ·linarith only[m0,m2,m9,w0,ut,ay,high.eq,q3,q2,q0,q1,j1,g7,f6]
       ·rcases step53 b (0) with q6|q6
        ·rcases step53 i (0) with q7|q7
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
          ·linarith only[m0,m2,w0,ut,ay,high.eq,q3,q2,q0,q1,j1,f6,q6,q8]
          ·rcases splitGap53 h.q.hp (by decide) (22) with j0|j0
           ·rcases step53 k (53) with q9|q9
            ·exfalso;linarith only[ya,lm,high.w5,q2,q0,q1,j1,q7,q8,q9]
            ·rcases step53 p (156) with j5|j5
             ·exfalso;linarith only[w7,high.eq,high.w5,q2,q1,f6,q7,j0,q9,j5]
             ·rcases step53 w (87) with j7|j7
              ·linarith only[m0,m2,w0,ut,ya,hg,high.eq,q3,q1,f6,q6,q8,q9,j7]
              ·exfalso;linarith only[w7,high.w5,q2,q7,j0,j7]
           ·rcases step53 r (46) with q9|q9
            ·exfalso;linarith only[m2,q1,j1,j0,q9]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j5|j5
             ·linarith only[m0,w7,m2,w0,ut,ay,high.eq,q2,q0,q1,f6,q6,q9,j5]
             ·rcases splitGap53 h.q.hp (by decide) (23) with j7|j7
              ·exfalso;linarith only[w7,ya,hg,high.eq,high.w5,q7,j5,j7]
              ·rcases step53 k (54) with f1|f1
               ·exfalso;linarith only[high.w5,q2,q0,q1,j1,q7,j7,f1]
               ·rcases splitGap53 h.q.hp (by decide) (25) with f5|f5
                ·linarith only[m0,w7,m2,w0,ut,ay,high.eq,high.w5,q2,q1,f6,q6,f1,f5]
                ·linarith only[m0,w0,ut,ay,high.eq,high.w5,q2,q0,q1,j1,f6,q6,q7,f5]
         ·exfalso;linarith only[w7,q1,j1,q7]
        ·exfalso;linarith only[w7,m9,q1,j1,q6]
      ·linarith only[m0,w6,m9,w0,ut,ay,ie,lm,high.eq,high.w5,q2,q0,q1,j8]
      ·linarith only[m0,w6,m9,w0,ut,ay,ie,lm,high.eq,high.w5,q2,q0,q1,j8]
     ·linarith only[m0,m2,m9,w0,h.pay.floor,yn,ie,high.eq,q3,q2,q0,q1,j3,g8]
   ·linarith only[w6,m2,w8,x0,x1,w4,w0,av,yn,lm,high.eq,high.w2,q2,j4]
   ·linarith only[w6,m2,w8,x0,x1,w4,w0,av,yn,lm,high.eq,high.w2,q2,j4]
   ·linarith only[w6,m2,w8,x0,x1,w4,w0,ut,yn,cm,lm,high.eq,high.w2,j4]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x268p0r0
