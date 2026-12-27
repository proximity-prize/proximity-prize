import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofE3263x48tr7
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
theorem pay72PriceProofE3263x48tr7:EvenRules53 32 ⟨10294349236,10084998224,-13488416163,3762856702,3930443816,-6310365163,-4633308661,5698783,1573317203,10722549372,139567346,7341867796,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t1:=h.q.hc;have t3:=h.q.hi;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,j6,j8⟩|⟨q2,q7,j6,j8⟩|⟨q2,q7,j6,j8⟩|⟨q2,q7,j6,j8⟩|⟨q2,q7,j6,j8⟩
   ·linarith only[t1,t3,o9,w1,w3,o6,un,yn,ay,erz,az,q3,q2]
   ·rcases step53 w (0) with q1|q1
    ·linarith only[t1,t3,o9,w1,w3,o6,o3,un,yn,ezr,q3,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[t1,o9,w3,o6,o3,un,ay,ez,erz,kz,q7,q1,q0]
     ·linarith only[t1,o8,t3,w1,w3,o6,o3,un,ay,ez,q3,q7,q0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[t1,t3,w1,w3,o6,o3,un,ay,erz,az,q3,q7,q1]
    ·linarith only[t1,o8,t3,o9,w1,w3,o6,o3,un,erz,q3,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[t1,t3,w1,w3,o6,o3,un,ay,erz,az,q3,q7,q1]
    ·linarith only[t1,o8,t3,o9,w1,w3,o6,o3,un,erz,q3,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[t1,t3,w1,w3,o6,o3,un,ay,erz,az,q3,q7,q1]
    ·linarith only[t1,o8,t3,o9,w1,w3,o6,o3,un,erz,q3,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[t1,w1,w3,o6,o3,un,ay,erz,az,q3,q7,j8,q1]
    ·linarith only[t1,o8,t3,w1,w3,o6,o3,un,erz,az,q3,q7,q1]
   ·linarith only[t1,o9,w1,w3,o6,o3,un,ay,ez,erz,q3,q7,j8]
  ·linarith only[t1,h.q.he.1,o9,w1,w3,o6,o3,h.pay.floor,un,ay,erz,az,q3]
  ·linarith only[t1,o8,t3,w1,w3,o6,o3,un,yn,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q2|⟨q2,q7,j6,j8,y3,y4⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,q2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,q3,q2,j6,j8]
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o5:=h.pay.floor;have o6:=h.pay.pos;have o7:=h.q.he.1;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t0:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have w0:=h.bi;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·exfalso;linarith only[o8,o9,t0,h.q.ha,w1,w3,hg,high.eq,q3,q2]
   ·rcases h.mains60 high.toHigh53 with ⟨q1,q8⟩|⟨q1,q8,j9,f0⟩|⟨q1,q8,j9,f0⟩|⟨q1,q8,j9,f0,g7⟩|⟨q1,q8,j9,f0,g7⟩
    ·linarith only[o8,o9,w0,un,yn,cm,hg,ie,high.eq,high.w2,q3,q2,q1,q8]
    ·linarith only[o8,o9,t0,w0,o3,un,yn,cm,high.eq,high.w2,q3,q2,j9,f0]
    ·exfalso;linarith only[o8,h.q.ha,hg,lm,high.eq,high.w2,q3,q8]
    ·exfalso;linarith only[o9,t0,hg,ie,lm,high.eq,q3,q8]
    ·exfalso;linarith only[o9,t0,hg,ie,lm,high.eq,q3,q8]
  ·rcases h.bucket hg with q2|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,q8⟩|q1|⟨q1,q8,j9,f0⟩|⟨q1,q8,j9,f0⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
      ·rcases step53 r (22) with q5|q5
       ·exfalso;linarith only[o9,av,hg,ie,lm,q3,q1,q0,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exfalso;linarith only[o8,o9,t0,w1,w3,av,hg,high.eq,q1,q0,q4,q6]
        ·linarith only[t1,t0,w0,uv,ay,lm,high.eq,q2,q1,q8,q0,q4,q5,q6]
      ·rcases step53 k (22) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
         ·linarith only[t1,o7,t3,o9,w1,w3,o6,av,ay,hg,high.eq,q1,q0,q9]
         ·exfalso;linarith only[o9,ay,ie,high.eq,high.w5,q2,q4,q5,q6,q9]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
         ·linarith only[t1,o7,t3,w1,w3,o6,uv,ya,hg,high.eq,q1,q0,q6,q9]
         ·exfalso;linarith only[o9,t0,ie,high.w5,q2,q4,q5,q9]
       ·rcases splitGap53 h.q.hp (by decide) (12) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
         ·exfalso;linarith only[o8,h.q.ha,hg,high.eq,q5,q6,q9]
         ·linarith only[t1,o7,w0,uv,ay,ie,high.eq,high.w5,q2,q1,q8,q0,q4,q9]
        ·rcases step53 k (23) with q9|q9
         ·rcases h.cash67 with j5|⟨j5,y5⟩
          ·exfalso;linarith only[q1,j5]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j3|j3
           ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
            ·linarith only[t1,o7,t3,w0,uv,ay,high.eq,q2,q1,q8,q0,q5,j3,j1]
            ·exfalso;linarith only[o9,ay,ie,high.eq,high.w5,q2,q6,q9,j3,j1]
           ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
            ·linarith only[t1,o7,t3,w1,w3,uv,ay,high.eq,q2,q1,q8,q0,q5,j1]
            ·exfalso;linarith only[o9,t0,ie,high.w5,q2,q6,q9,j1]
         ·rcases step53 r (27) with j5|j5
          ·rcases splitGap53 h.q.hp (by decide) (13) with j3|j3
           ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
            ·exfalso;linarith only[o9,av,hg,high.eq,q1,q0,q9,j5,j1]
            ·linarith only[t1,o7,w0,uv,ay,ie,high.eq,high.w5,q2,q1,q8,q0,q6,j1]
           ·exfalso;linarith only[o7,j5,j3]
          ·rcases step53 w (48) with j3|j3
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with j1|j1
            ·linarith only[t1,o7,t3,w0,uv,ay,high.eq,q2,q1,q8,q0,q9,j5,j1]
            ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
             ·linarith only[t1,o7,t3,w3,uv,ay,high.eq,q2,q1,q8,q0,q9,j3,j4]
             ·linarith only[t1,o7,t3,w0,uv,high.eq,q2,q1,q8,q0,j5,j3,j1,j4]
           ·rcases h.cash67 with j1|⟨j1,g8⟩
            ·exfalso;linarith only[q1,j1]
            ·rcases step53 k (24) with j4|j4
             ·linarith only[t1,o9,w1,w3,ay,ie,high.eq,high.w5,q2,q1,q0,j3,g8,j4]
             ·linarith only[t1,o7,t3,w1,w3,uv,ay,high.eq,high.w5,q2,q1,q0,g8,j4]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith only[t1,o7,o9,w1,w3,o6,un,yn,hg,ie,la,high.eq,q0,q4]
      ·linarith only[t1,t3,w0,un,ay,ie,lm,high.eq,high.w2,high.w5,q2,q8,q0,q4]
    ·rcases step53 k (21) with q0|q0
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 w (38) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (1) with q6|q6
        ·linarith only[t1,o9,h.q.ha,w1,w3,o6,un,ut,yn,hg,ie,hw,high.eq,q6]
        ·linarith only[t1,t3,w1,w3,o6,un,ut,av,yn,hg,ie,high.eq,q5,q6]
       ·rcases step53 e (0) with q6|q6
        ·exfalso;linarith only[o9,w1,w3,ie,high.eq,q2,q1,q4,q5,q6]
        ·linarith only[t1,o9,t0,w1,w3,o6,un,ut,yn,hg,la,high.eq,q4,q6]
      ·exfalso;linarith only[o9,ie,high.eq,high.w5,q3,q2,q1,q0,q4]
     ·rcases h.vCases with q4|⟨q4,j2,f2,j7,g0,y6⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[t1,o7,t3,w0,o6,o3,un,yn,high.eq,q2,q1,q0,q4,q5]
       ·rcases h.mains60 high.toHigh53 with ⟨q6,j0⟩|⟨q6,j0,f6,f3⟩|⟨q6,j0,f6,f3⟩|⟨q6,j0,f6,f3,g3⟩|⟨q6,j0,f6,f3,g3⟩
        ·linarith only[t1,o7,t3,w0,un,yn,high.eq,q3,q2,q1,q4,q5,q6,j0]
        ·rcases step53 p (79) with q9|q9
         ·linarith only[t1,o9,w0,o3,un,yn,ie,high.eq,q3,q2,q1,q5,f3,q9]
         ·linarith only[t1,o7,t3,w0,o3,un,yn,high.eq,q3,q2,q4,q5,j0,q9]
        ·exfalso;linarith only[t3,high.eq,q3,q2,q1,q4,j0,f6]
        ·exfalso;linarith only[o7,high.eq,q3,q2,q1,j0]
        ·exfalso;linarith only[o7,high.eq,q3,q2,q1,j0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[t1,t3,w0,o6,o3,un,yn,ie,high.eq,q2,q1,q0,q4,q5]
       ·linarith only[t1,t3,w0,o3,o5,un,yn,ie,high.eq,q3,q2,q1,q4,q5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
     ·exfalso;linarith only[ay,q8,q0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (13) with q5|q5
       ·linarith only[t1,o9,w1,w3,o6,o3,un,hg,ie,high.eq,q8,q0,q4,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·linarith only[t1,o7,t3,w1,w3,o6,o3,un,ay,ie,high.eq,q2,q5,q6]
        ·linarith only[t1,o7,t3,w1,w3,o6,o3,un,hg,ie,q4,q5,q6]
      ·rcases h.mains60 high.toHigh53 with ⟨q5,g1⟩|⟨q5,g1,g4,g2⟩|⟨q5,g1,g4,g2⟩|⟨q5,g1,g4,g2,g9⟩|⟨q5,g1,g4,g2,g9⟩
       ·exfalso;linarith only[q1,q5]
       ·rcases h.vCases with q6|⟨q6,j0,f6,f3,g3,y7⟩
        ·linarith only[t1,t3,w0,o3,un,high.eq,q2,q8,j9,f0,q0,q4,g1,q6]
        ·exfalso;linarith only[q8,j0]
       ·linarith only[t1,t3,w0,o3,un,ie,high.eq,q2,q8,j9,f0,q0,q4,g1]
       ·linarith only[t1,o7,o9,w0,o3,un,ie,high.eq,q2,q8,j9,q0,q4,g2]
       ·linarith only[t1,o7,o9,w0,o3,un,ie,high.eq,q2,q8,j9,q0,q4,g2]
    ·rcases h.vCases with q0|⟨q0,f1,f8,f7,y0,y8⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exfalso;linarith only[ay,q8,q4]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[t1,o8,o9,w1,w3,o6,o3,o5,un,ay,hg,high.eq,j9,q5]
       ·rcases h.mains60 high.toHigh53 with ⟨q6,j0⟩|⟨q6,j0,f6,f3⟩|⟨q6,j0,f6,f3⟩|⟨q6,j0,f6,f3,g3⟩|⟨q6,j0,f6,f3,g3⟩
        ·exfalso;linarith only[q1,q6]
        ·linarith only[t1,t3,w0,o3,un,high.eq,q2,q8,f0,q0,q4,q5,j0,f6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q9|q9
         ·rcases step53 k (27) with j5|j5
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j3|j3
           ·rcases step53 b (0) with j1|j1
            ·rcases step53 i (0) with j4|j4
             ·rcases splitGap53 h.q.hp (by decide) (11) with f4|f4
              ·rcases step53 a (2) with f5|f5
               ·exfalso;linarith only[t3,high.eq,q3,q2,q0,q5,j0,j5,f5]
               ·linarith only[t1,o3,un,lm,high.w5,q2,f0,q0,q4,q5,j1,j4,f4,f5]
              ·exfalso;linarith only[high.w5,q2,q0,q5,j0,j5,j4,f4]
             ·exfalso;linarith only[o8,q0,j0,j4]
            ·exfalso;linarith only[o8,w0,q0,j0,j1]
           ·rcases step53 b (0) with j1|j1
            ·rcases step53 i (0) with j4|j4
             ·exfalso;linarith only[ya,high.eq,high.w5,q2,q0,q5,j0,j5,j3,j4]
             ·exfalso;linarith only[o8,q0,j0,j4]
            ·exfalso;linarith only[o8,w0,q0,j0,j1]
          ·rcases step53 e (0) with j3|j3
           ·exfalso;linarith only[t3,q0,j0,j3]
           ·rcases splitGap53 h.q.hp (by decide) (12) with j1|j1
            ·linarith only[t1,t3,w0,o3,un,ay,high.eq,high.w5,q2,f0,q0,j5,j3,j1]
            ·linarith only[t1,t3,w0,o3,un,ay,high.eq,q2,f0,q0,q5,q9,j3,j1]
         ·rcases step53 k (27) with j5|j5
          ·exfalso;linarith only[o8,ya,high.eq,high.w5,q2,q0,q5,j0,q9,j5]
          ·rcases step53 e (0) with j3|j3
           ·exfalso;linarith only[t3,q0,j0,j3]
           ·rcases step53 p (12) with j1|j1
            ·rcases step53 w (47) with j4|j4
             ·linarith only[t1,w0,o3,o5,un,ya,hg,high.eq,q0,q9,j5,j3,j1,j4]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with f4|f4
              ·exfalso;linarith only[o8,ay,high.eq,high.w5,q2,q0,j0,j4,f4]
              ·rcases splitGap53 h.q.hp (by decide) (13) with f5|f5
               ·exfalso;linarith only[o8,ya,hg,high.eq,high.w5,q0,j0,f4,f5]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with f9|f9
                ·linarith only[t1,w0,o3,o5,un,ay,high.eq,q2,q0,q5,j3,j1,f5,f9]
                ·rcases step53 b (0) with g5|g5
                 ·rcases step53 i (0) with g6|g6
                  ·linarith only[t1,o3,o5,un,ya,high.eq,high.w5,q2,q0,q5,j3,f9,g5,g6]
                  ·exfalso;linarith only[o8,q0,j0,g6]
                 ·exfalso;linarith only[o8,w0,q0,j0,g5]
            ·rcases step53 r (26) with j4|j4
             ·exfalso;linarith only[o8,ya,hg,high.eq,high.w5,q0,j0,q9,j4]
             ·rcases step53 w (47) with f4|f4
              ·linarith only[t1,t3,w0,o3,un,hg,q0,q9,j5,j3,j1,j4,f4]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with f5|f5
               ·exfalso;linarith only[o8,ay,high.eq,high.w5,q2,q0,j0,f4,f5]
               ·rcases splitGap53 h.q.hp (by decide) (13) with f9|f9
                ·exfalso;linarith only[o8,ya,hg,high.eq,high.w5,q0,j0,f5,f9]
                ·linarith only[t1,t3,w0,o3,un,ay,high.eq,high.w5,q2,q0,q5,j3,j1,f9]
        ·linarith only[t1,o7,w0,o3,un,ay,ie,lm,high.eq,high.w5,q2,q0,q5,f3]
        ·linarith only[t1,o7,w0,o3,un,ay,ie,lm,high.eq,high.w5,q2,q0,q5,f3]
     ·exfalso;linarith only[q8,f1]
   ·linarith only[o7,t3,w1,w3,o6,o3,un,yn,ie,lm,la,high.eq,q2,q7]
   ·linarith only[o7,t3,w1,w3,o6,o3,un,yn,ie,lm,la,high.eq,q2,q7]
   ·linarith only[o7,t3,w1,w3,o6,o3,un,yn,cm,ie,lm,high.eq,high.w2,q7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE3263x48tr7
section ProofsLocalPay71PriceProofE3263x90p0r1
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
theorem pay71PriceProofE3263x90p0r1:EvenRules53 32 ⟨20000003000,9593024179,-10844062929,5504357498,4902621724,-10406978821,-6251455410,674416943,2095931998,12569770470,203489416,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t1:=h.q.hc;have t3:=h.q.hi;have w0:=h.bi;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,j6,j8⟩|⟨q2,q7,j6,j8⟩|⟨q2,q7,j6,j8⟩|⟨q2,q7,j6,j8⟩|⟨q2,q7,j6,j8⟩
   ·linarith only[t1,o9,w0,w3,o6,yn,ay,ez,ezr,erz,az,q3,q2]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[t1,h.q.he.1,o9,w3,o6,o3,un,yn,ez,ezr,q3,q1]
    ·rcases step53 r (0) with q0|q0
     ·linarith only[t1,t3,w0,o6,o3,re,un,yn,ezr,q3,q1,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·linarith only[t1,o9,w0,o6,o3,ut,ay,ez,erz,q3,q7,q0,q4]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·linarith only[t1,o9,w0,o6,o3,ut,ez,erz,q3,q0,q4,q5]
       ·linarith only[t1,o9,w0,w3,o6,o3,ut,ay,ez,erz,q3,q7,q5]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[t1,o9,w0,w3,o6,o3,ut,ay,ez,q3,q7,j6,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·exfalso;linarith only[o8,q3,q7,j6,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·linarith only[t1,t3,w0,w3,o6,o3,ut,ay,ez,az,q3,q0,q4]
      ·linarith only[t1,o8,t3,w0,w3,o6,o3,ut,q3,q1,q0,q4]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[t1,o9,w0,w3,o6,o3,ut,ay,ez,q3,q7,j6,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·exfalso;linarith only[o8,q3,q7,j6,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·linarith only[t1,t3,w0,w3,o6,o3,ut,ay,ez,az,q3,q0,q4]
      ·linarith only[t1,o8,t3,o9,w0,w3,o6,o3,ut,erz,q1,q4]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[t1,o9,w0,w3,o6,o3,ut,ay,ez,q3,q7,j6,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·exfalso;linarith only[o8,q3,q7,j6,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·linarith only[t1,w0,w3,o6,o3,ut,ay,ez,erz,az,q3,q0,q4]
      ·linarith only[t1,o8,t3,o9,w0,w3,o6,o3,ut,erz,q1,q4]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[t1,o9,w0,w3,o6,o3,ut,ay,ez,q3,q7,j6,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
     ·linarith only[t1,o8,w0,o3,ut,ay,ez,erz,q3,q7,j8,q1,q0]
     ·linarith only[t1,o8,t3,o9,w0,w3,o6,o3,ut,erz,q1,q0]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[t1,o9,w0,w3,o6,o3,ut,ay,ez,q3,q7,j6,q1]
    ·linarith only[t1,o9,w0,w3,o3,ut,ay,ez,erz,q3,q7,j8,q1]
  ·linarith only[t1,o9,w0,o6,o3,h.pay.floor,ut,ay,ez,erz,az,hz.hw,q3]
  ·linarith only[t1,o8,o9,w0,w3,o6,o3,uk,yn,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,yn,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o5:=h.pay.floor;have o6:=h.pay.pos;have o7:=h.q.he.1;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t0:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have t5:=h.q.ha;have w0:=h.bi;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases step53 w (38) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (1) with q1|q1
    ·linarith only[o9,t5,w3,o6,o3,av,yn,cm,hg,ie,la,hw,high.eq,q1]
    ·linarith only[t3,t5,w0,o6,o3,un,av,yn,cm,hg,ie,high.eq,q2,q1]
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,q8⟩|q1|⟨q1,q8,j9,f0⟩|⟨q1,q8,j9,f0⟩
    ·rcases h.uCases with q0|⟨q0,f1,f8,f7,y0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·exfalso;linarith only[q1,q0,q4]
      ·rcases step53 k (19) with q5|q5
       ·rcases step53 e (0) with q6|q6
        ·exfalso;linarith only[o9,w1,w3,ie,q2,q5,q6]
        ·linarith only[o9,w0,w3,o6,un,yn,cm,hg,la,high.eq,q3,q4,q5,q6]
       ·linarith only[w1,w0,w3,o6,un,ay,cm,hg,ie,high.eq,q3,q2,q4,q5]
     ·rcases step53 r (27) with q4|q4
      ·linarith only[o9,w0,w3,o6,um,ay,cm,hg,ie,high.eq,q3,q1,f8,q4]
      ·linarith only[o7,t3,o9,w0,w3,o6,um,ay,cm,hg,high.eq,q3,q1,q4]
    ·rcases h.bucket hg with q0|⟨q0,f1⟩|⟨q0,f1⟩|⟨q0,f1⟩
     ·rcases step53 e (0) with q4|q4
      ·exfalso;linarith only[o9,w1,w3,ie,high.eq,q3,q2,q1,q0,q4]
      ·rcases splitGap53 h.q.hp (by decide) (12) with q5|q5
       ·linarith only[t1,o9,t0,w3,o6,un,ut,yn,hg,la,high.eq,q3,q4,q5]
       ·exfalso;linarith only[high.eq,q2,q1,q0,q4,q5]
     ·linarith only[o9,t5,w3,o6,o3,av,yn,ie,la,hw,high.eq,q3,q0,f1]
     ·exfalso;linarith only[o9,t0,t5,w1,w3,hw,high.eq,q3,q0]
     ·exfalso;linarith only[o9,t0,t5,w1,w3,hw,high.eq,q3,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
     ·exfalso;linarith only[ay,q8,q0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·rcases step53 w (39) with q5|q5
       ·rcases step53 k (19) with q6|q6
        ·linarith only[o9,w0,w3,o6,o3,ut,cm,hg,high.eq,q8,q0,q4,q5,q6]
        ·rcases h.vCases with q9|⟨q9,y1,y9,o0,o1,o2⟩
         ·linarith only[t3,w0,o6,o3,ut,cm,hg,q3,q2,q0,q4,q6,q9]
         ·exfalso;linarith only[q8,y1]
       ·linarith only[o9,w0,w3,o6,o3,ut,cm,hg,ie,q3,q0,q4,q5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases h.bucket hg with q6|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩
        ·linarith only[t1,o7,o9,w1,w0,w3,o6,o3,ut,ay,high.eq,q4,q5,q6]
        ·exfalso;linarith only[o9,t0,w1,w3,hw,high.eq,q3,q8,q6]
        ·exfalso;linarith only[o9,t0,w1,w3,hw,high.eq,q3,q8,q6]
        ·exfalso;linarith only[o9,t0,w1,w3,hw,high.eq,q3,q8,q6]
       ·linarith only[o7,o9,w1,w0,w3,o6,o3,ut,ya,cm,hg,high.eq,q3,q5]
    ·linarith only[o8,t3,o9,w1,w3,o3,o5,ut,ay,cm,hg,high.eq,q3,j9]
  ·rcases h.bucket hg with q2|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
   ·rcases h.vCases with q1|⟨q1,q8,j9,f0,g7,y2⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q0,f1⟩|q0|⟨q0,f1,f8,f7⟩|⟨q0,f1,f8,f7⟩
     ·rcases h.cash67 with q4|⟨q4,j2⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[t1,o7,w0,un,ay,ie,lm,high.eq,high.w5,q3,q2,q1,f1,j2]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j2⟩|⟨q4,j2,f2,j7⟩|⟨q4,j2,f2,j7⟩|⟨q4,j2,f2,j7,g0⟩|⟨q4,j2,f2,j7,g0⟩
      ·linarith only[t1,w0,o6,o5,un,yn,ie,lm,high.eq,q3,q2,q1,q0,j2]
      ·rcases step53 p (53) with q5|q5
       ·linarith only[t1,o8,o9,t0,w0,o3,ut,yn,high.eq,q3,q2,j2,j7,q5]
       ·rcases step53 e (0) with q6|q6
        ·linarith only[t1,t3,t5,w0,o3,ut,yn,high.eq,q3,q2,q1,j2,j7,q6]
        ·linarith only[t1,o9,t0,w0,o3,ut,yn,high.eq,high.w2,q3,q2,f2,q5,q6]
      ·linarith only[t1,o8,w0,o3,ut,yn,lm,high.eq,q3,q2,q1,q0,j2,j7]
      ·exfalso;linarith only[o9,ie,lm,high.eq,q0,j2]
      ·exfalso;linarith only[o9,ie,lm,high.eq,q0,j2]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j2⟩|⟨q4,j2,f2,j7⟩|⟨q4,j2,f2,j7⟩|⟨q4,j2,f2,j7,g0⟩|⟨q4,j2,f2,j7,g0⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[t1,t3,w0,o3,ut,ay,high.eq,q3,q2,q1,f1,f8,f7,j2]
      ·linarith only[t1,t3,w0,o3,ut,ay,high.eq,q3,q2,q1,f1,f8,f7,j2]
      ·linarith only[t1,o7,o9,w0,o3,ut,ay,ie,high.eq,q3,q2,f1,f8,j7]
      ·linarith only[t1,o7,o9,w0,o3,ut,ay,ie,high.eq,q3,q2,f1,f8,j7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j2⟩|⟨q4,j2,f2,j7⟩|⟨q4,j2,f2,j7⟩|⟨q4,j2,f2,j7,g0⟩|⟨q4,j2,f2,j7,g0⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[t1,t3,w0,o3,ut,ay,high.eq,q3,q2,q1,f1,f7,j2,f2]
      ·rcases step53 b (0) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q6|q6
        ·rcases step53 k (27) with q9|q9
         ·rcases splitGap53 h.q.hp (by decide) (11) with j5|j5
          ·linarith only[t1,t3,o3,ut,ay,lm,high.eq,q3,q2,q1,f7,j2,q5,j5]
          ·linarith only[t1,o3,ut,ay,high.eq,high.w5,q3,q2,q1,f7,j2,q5,q9,j5]
         ·linarith only[t1,t3,o3,ut,ay,high.eq,high.w5,q2,q1,f7,j2,q5,q6,q9]
        ·rcases step53 k (27) with q9|q9
         ·exfalso;linarith only[o8,ya,high.eq,high.w5,q3,q2,q1,j2,q6,q9]
         ·linarith only[t1,t3,o3,o5,ut,ay,high.eq,high.w5,q2,q1,j2,q5,q6,q9]
       ·exfalso;linarith only[o8,w0,q1,j2,q5]
      ·linarith only[t1,o7,o9,w0,o3,ut,ay,ie,lm,high.eq,high.w5,q3,q2,j7]
      ·linarith only[t1,o7,o9,w0,o3,ut,ay,ie,lm,high.eq,high.w5,q3,q2,j7]
    ·linarith only[t1,t0,w0,o3,o5,yn,ie,high.eq,high.w2,q3,q2,q1,q8,y2]
   ·linarith only[o7,t3,o9,w0,w3,o6,o3,av,yn,lm,high.eq,high.w2,q2,q7]
   ·linarith only[o7,t3,o9,w0,w3,o6,o3,av,yn,lm,high.eq,high.w2,q2,q7]
   ·linarith only[o7,t3,o9,w0,w3,o6,o3,ut,yn,cm,lm,high.eq,high.w2,q7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE3263x90p0r1
