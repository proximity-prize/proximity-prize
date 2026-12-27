import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofE6463x120p0r0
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
theorem pay71PriceProofE6463x120p0r0:EvenRules53 64 ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,hz.hw,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.pos;have o4:=h.q.hc;have o6:=h.q.hi;have t4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q0|⟨q0,j0,j9,f0,g6,g7⟩
   ·linarith only[o4,h.q.he.1,o6,h.q.hr,t4,h.so,y9,y6,un,hg,hw,q0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
    ·linarith only[o4,o6,t4,h.so,y9,y6,un,hg,ie,q0,j9,q1]
    ·exfalso;linarith only[h.q.hv.2,hw,q3,q0,q1]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
   ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
    ·linarith only[o4,o6,t4,y9,y6,un,uv,hg,ie,q3,q0,q1]
    ·linarith only[o4,h.q.hv.2,t4,h.pay.floor,un,uv,av,rb,hg,ie,hw,q0,q1]
   ·rcases step53 k (3) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j1,j6,j4,f3,g0⟩
     ·linarith only[o4,h.q.he.1,o6,t4,h.so,y9,y6,un,hg,hw,q3,q2]
     ·linarith only[o4,o6,t4,y9,y6,un,hg,ie,q0,q1,q2,j4]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
     ·linarith only[o4,o6,t4,y9,y6,un,uv,hg,ie,hw,q1,q2]
     ·linarith only[o4,o6,t4,h.so,y9,y6,un,uv,hg,ie,hw,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y8:=h.pay.floor;have y9:=h.pay.pos;have o0:=h.q.he.1;have o1:=h.q.he.2;have o2:=h.q.hv.1;have o3:=h.q.hv.2;have o4:=h.q.hc;have o6:=h.q.hi;have o8:=h.q.ha;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
  ·rcases step53 r (42) with q0|q0
   ·exfalso;linarith only[o2,o3,o8,hg,ie,lm,q0]
   ·rcases h.vCases with q1|⟨q1,q7,f5,f6,g2,g3⟩
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·exfalso;linarith only[o1,o2,o3,o8,t4,t5,hg,high.eq,q3,q4]
      ·rcases h.mains60 high.toHigh53 with ⟨q6,j3⟩|⟨q6,j3,f4,j5⟩|⟨q6,j3,f4,j5⟩|⟨q6,j3,f4,j5,g9⟩|⟨q6,j3,f4,j5,g9⟩
       ·rcases h.cash67 with q5|⟨q5,y0⟩
        ·exfalso;linarith only[q6,q5]
        ·linarith only[o4,o3,t4,y8,un,lm,high.eq,q3,q0,q1,q2,q4,y0]
       ·linarith only[o4,t4,y6,un,high.eq,q3,q0,q1,q2,q4,j3,f4,j5]
       ·linarith only[o4,o1,t4,y6,un,lm,high.eq,q3,q1,q2,q4,j3,j5]
       ·exfalso;linarith only[o2,o3,hg,ie,lm,high.eq,q3,j3]
       ·exfalso;linarith only[o2,o3,hg,ie,lm,high.eq,q3,j3]
     ·exfalso;linarith only[o1,o2,o3,o8,lm,q3,q2]
     ·exfalso;linarith only[o1,o2,o3,o8,lm,q3,q2]
     ·exfalso;linarith only[o1,o2,o3,o8,lm,q3,q2]
    ·exfalso;linarith only[o1,o3,hg,high.eq,high.w2,q3,q1,q7]
  ·rcases h.vCases with q0|⟨q0,j0,j9,f0,g6,g7⟩
   ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (25) with q4|q4
      ·rcases step53 k (37) with q6|q6
       ·rcases splitMultiple53 hb0 (by decide) (1) with q5|q5
        ·exfalso;linarith only[o1,o2,o3,o8,t4,t5,hg,high.eq,q4,q5]
        ·exfalso;linarith only[o2,o3,o8,t4,t5,hg,high.eq,q6,q5]
       ·rcases step53 i (0) with q5|q5
        ·exfalso;linarith only[o1,o2,o8,t4,hg,la,high.eq,q2,q4,q5]
        ·linarith only[o4,t4,y9,y6,un,hg,ie,q0,q2,q4,q6,q5]
      ·rcases h.highCash64 high.toHigh53 with ⟨q6,j3⟩|q6|⟨q6,j3,f4,j5⟩|⟨q6,j3,f4,j5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·linarith only[o4,o0,o2,t4,t5,y9,av,hg,ie,high.eq,q2,q6,q5]
        ·rcases step53 k (38) with q8|q8
         ·linarith only[o4,o0,o2,t4,t5,y9,un,hg,ie,q4,q5,q8]
         ·linarith only[o4,o0,o6,t4,t5,y9,un,hg,q0,q2,q5,q8]
       ·rcases step53 k (38) with q5|q5
        ·linarith only[o4,o0,o2,t4,t5,y9,y6,un,hg,ie,q4,q5]
        ·linarith only[o4,o0,o6,t4,y9,y6,un,high.eq,q0,q1,q2,q6,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·exfalso;linarith only[ay,j3,q5]
        ·rcases step53 r (52) with q8|q8
         ·exfalso;linarith only[o2,t4,t5,hg,ie,high.eq,q2,q4,j3,q8]
         ·rcases splitGap53 h.q.hp (by decide) (26) with q9|q9
          ·linarith only[o4,o6,t4,t5,y9,y6,un,hg,q0,q2,q8,q9]
          ·linarith only[o4,o0,o6,t4,t5,y9,y6,un,hg,q0,q2,q9]
       ·linarith only[o4,o1,o2,o3,t4,t5,y6,y8,un,hg,high.eq,q2,f4]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j2⟩|⟨q4,j2,f1,j8⟩|⟨q4,j2,f1,j8⟩|⟨q4,j2,f1,j8,g8⟩|⟨q4,j2,f1,j8,g8⟩
      ·rcases h.cash67 with q6|⟨q6,j3⟩
       ·exfalso;linarith only[q4,q6]
       ·linarith only[o4,o0,t4,y8,un,ie,lm,high.eq,high.w5,q0,q1,q2,j3]
      ·linarith only[o4,o0,o6,t4,y6,un,high.eq,q3,q0,q1,q2,j2,j8]
      ·rcases h.highCash64 high.toHigh53 with ⟨q6,j3⟩|q6|⟨q6,j3,f4,j5⟩|⟨q6,j3,f4,j5⟩
       ·exfalso;linarith only[q4,q6]
       ·exfalso;linarith only[o6,high.eq,q3,q0,q1,j2,f1,q6]
       ·linarith only[o4,o6,t4,y6,un,high.eq,q3,q0,q1,q2,j2,f4,j5]
       ·rcases step53 i (0) with q5|q5
        ·rcases step53 a (18) with q8|q8
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with q9|q9
          ·rcases splitGap53 h.q.hp (by decide) (25) with j7|j7
           ·rcases step53 a (14) with f8|f8
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with f9|f9
             ·rcases splitGap53 h.q.hp (by decide) (24) with f2|f2
              ·linarith only[o4,t4,y6,un,high.eq,high.w5,q0,q1,q2,j2,j5,q5,f2]
              ·linarith only[o4,o6,t4,y6,un,ay,high.eq,q0,q1,q2,j2,j5,f9,f2]
             ·rcases step53 r (50) with f2|f2
              ·exfalso;linarith only[ya,hg,high.eq,high.w5,q0,j2,q5,f9,f2]
              ·linarith only[o4,o1,o6,t4,y6,un,high.eq,q0,q1,q2,j5,f8,f2]
            ·linarith only[o4,t4,y6,un,high.eq,high.w5,q0,q1,q2,j5,q5,j7,f8]
           ·linarith only[o4,o6,t4,y6,un,ay,high.eq,q0,q1,q2,j2,j5,q9,j7]
          ·rcases step53 w (93) with j7|j7
           ·linarith only[o4,o1,o6,t4,y6,un,ya,hg,high.eq,q0,q2,j5,q9,j7]
           ·exfalso;linarith only[high.eq,high.w5,q0,q1,j2,q5,q8,j7]
         ·rcases step53 p (52) with q9|q9
          ·exfalso;linarith only[y8,high.eq,high.w5,q0,q1,q2,j2,q5,q8,q9]
          ·rcases step53 e (0) with j7|j7
           ·exfalso;linarith only[o6,q0,j2,j7]
           ·linarith only[o4,t4,y6,y8,un,high.eq,high.w5,q0,q1,q2,q5,q8,j7]
        ·exfalso;linarith only[o1,q0,j2,q5]
      ·linarith only[o4,o0,t4,y6,un,ie,lm,high.eq,high.w5,q0,q1,q2,j8]
      ·linarith only[o4,o0,t4,y6,un,ie,lm,high.eq,high.w5,q0,q1,q2,j8]
    ·linarith only[o0,o6,t4,t5,y9,y6,un,lm,high.eq,high.w2,q0,q1,q7]
    ·linarith only[o0,o6,t4,t5,y9,y6,un,lm,high.eq,high.w2,q0,q1,q7]
    ·linarith only[o6,o2,t4,t5,y9,y6,un,cm,ie,lm,high.eq,high.w2,q7]
   ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
     ·rcases step53 w (76) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (1) with q6|q6
       ·exfalso;linarith only[hg,hw,high.eq,j0,f0,q6]
       ·linarith only[o4,o6,t4,y9,y6,un,hg,ie,high.eq,q0,j0,q4,q6]
      ·exfalso;linarith only[high.eq,j0,f0,q1,q2,q4]
     ·linarith only[o4,o6,t4,y6,y8,un,ie,high.eq,q3,q0,j0,q1,q2]
    ·linarith only[o6,t4,t5,y9,y6,un,ie,high.eq,high.w2,q0,j0,q1,q7]
    ·linarith only[o6,t4,t5,y9,y6,un,ie,high.eq,high.w2,q0,j0,q1,q7]
    ·linarith only[o6,t4,t5,y9,y6,un,cm,ie,high.eq,high.w2,q0,j0,q7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x120p0r0
section ProofsLocalPay71PriceProofE6463x233p0r15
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
theorem pay71PriceProofE6463x233p0r15 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.pos;have o1:=h.q.he.2;have o2:=h.q.hv.1;have o4:=h.q.hc;have o6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j9,f0⟩|⟨q0,j0,j9,f0⟩|⟨q0,j0,j9,f0⟩|⟨q0,j0,j9,f0⟩|⟨q0,j0,j9,f0⟩
   ·linarith only[o4,o6,o2,h.bi,h.so,y9,yn,ay,ezr,erz,az,q3,q0]
   ·rcases step53 e (0) with q1|q1
    ·linarith only[o4,o6,h.q.hr,h.q.hs,h.bi,y9,y6,ut,yn,erz,kz,q1]
    ·linarith only[o4,o6,o2,h.bi,y9,y6,ut,yn,ay,erz,q3,j0,q1]
   ·rcases splitMultiple53 hwke (by decide) (0) with q1|q1
    ·exfalso;linarith only[o1,q3,j0,j9,q1]
    ·linarith only[o4,o1,o6,o2,h.b0,h.so,y9,y6,ut,ay,az,q3,q1]
   ·rcases splitMultiple53 hwke (by decide) (0) with q1|q1
    ·exfalso;linarith only[o1,q3,j0,j9,q1]
    ·linarith only[o4,o6,o2,h.bi,h.so,y9,y6,ut,ay,erz,az,q3,q1]
   ·rcases splitMultiple53 hwke (by decide) (0) with q1|q1
    ·exfalso;linarith only[o1,q3,j0,j9,q1]
    ·linarith only[o4,o6,o2,h.bi,h.so,y9,y6,ut,ay,erz,az,q3,q1]
   ·linarith only[o4,o6,o2,h.bi,y9,y6,ut,ay,erz,az,q3,j0,f0]
   ·linarith only[o4,o2,h.b0,h.so,y9,y6,ut,ay,ez,erz,q3,j0,f0]
  ·linarith only[o4,o2,h.bi,h.so,y6,h.pay.floor,ut,ay,hmin,ez,erz,az,hz.hw,q3]
  ·linarith only[o4,o1,o6,h.q.hK,h.b0,h.so,y9,y6,ut,yn,hmin,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.pos;have o1:=h.q.he.2;have o4:=h.q.hc;have o6:=h.q.hi;have t3:=h.bi;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with q3|q3
  ·rcases step53 w (0) with q0|q0
   ·rcases h.vCases with q1|⟨q1,q7,f5,f6,g2,g3⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with q2|q2
     ·linarith only[o4,o1,o6,h.q.hK,t3,y9,y6,ut,yn,hmin,hg,q0,q1,q2]
     ·linarith only[o4,o6,t3,t5,y9,y6,re,ut,yn,hmin,hg,q0,q1,q2]
    ·rcases step53 w (-1) with q2|q2
     ·rcases splitMultiple53 hb0 (by omega) (-1) with q4|q4
      ·linarith only[o4,o1,o6,t3,t5,y9,y6,un,uk,yn,hmin,hg,q1,q4]
      ·linarith only[o4,o1,o6,t3,y9,y6,yn,hmin,hg,q1,f5,g3,q2,q4]
     ·rcases splitMultiple53 hwke (by decide) (0) with q4|q4
      ·exfalso;linarith only[o1,f6,q2,q4]
      ·linarith only[o4,o6,t3,y9,y6,yn,hmin,hg,ie,q3,q0,q1,g3,q4]
   ·rcases step53 i (0) with q1|q1
    ·rcases step53 k (0) with q2|q2
     ·exfalso;linarith only[h.q.hv.1,h.b0,t5,q0,q1,q2]
     ·rcases h.vCases with q4|⟨q4,j2,f1,j8,g8,y1⟩
      ·linarith only[o4,o1,o6,t3,t5,y9,y6,ut,yn,hmin,hg,q3,q2,q4]
      ·linarith only[o4,o1,h.b0,t5,y9,y6,yn,hmin,hg,q3,q0,q1,q4,y1]
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[o4,o1,h.q.hv.1,h.q.hv.2,h.b0,t5,y9,y6,re,uk,yn,hmin,hg,q2]
     ·linarith only[o4,o1,h.q.hv.2,t3,t5,y9,y6,ut,yn,hmin,hg,q3,q1,q2]
  ·linarith only[o4,o1,o6,t3,t5,y9,y6,av,yn,ay,hmin,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.pos;have o1:=h.q.he.2;have o2:=h.q.hv.1;have o3:=h.q.hv.2;have o4:=h.q.hc;have o6:=h.q.hi;have o8:=h.q.ha;have t3:=h.bi;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with q3|⟨q3,f7,y4,y5,y2,g1⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with q0|q0
   ·rcases splitMultiple53 hrp (by decide) (-206) with q1|q1
    ·rcases splitMultiple53 h.hd (by decide) (128) with q2|q2
     ·exfalso;linarith only[o1,o2,o3,o8,t4,t5,hg,high.eq,q0,q1,q2]
     ·rcases splitMultiple53 htri (by decide) (411) with q4|q4
      ·exfalso;linarith only[o1,o2,o3,o8,t4,t5,hg,high.eq,q0,q2,q4]
      ·rcases splitMultiple53 hgap (by decide) (207) with q6|q6
       ·linarith only[o4,o1,o2,t4,t5,y9,y6,ut,yn,hg,la,high.eq,q0,q4,q6]
       ·rcases splitMultiple53 h.hd (by decide) (129) with q5|q5
        ·exfalso;linarith only[o1,o2,o3,o8,t4,t5,high.eq,q0,q4,q6,q5]
        ·rcases splitMultiple53 hgre (by decide) (-414) with q8|q8
         ·rcases splitMultiple53 hkpe (by decide) (312) with q9|q9
          ·linarith only[o4,o2,o8,t4,y9,un,ut,yn,hg,ie,la,high.eq,q0,q5,q9]
          ·rcases splitMultiple53 hgap (by decide) (209) with j7|j7
           ·linarith only[o4,o1,o2,t4,t5,y9,y6,ut,yn,hg,la,high.eq,q0,q9,j7]
           ·rcases splitMultiple53 h.hd (by decide) (130) with f8|f8
            ·exfalso;linarith only[o1,q0,q9,j7,f8]
            ·rcases splitMultiple53 hgap (by decide) (210) with f9|f9
             ·linarith only[o4,o1,o2,t4,t5,y9,y6,ut,yn,hg,la,high.eq,q0,f8,f9]
             ·rcases splitMultiple53 hkpe (by decide) (315) with f2|f2
              ·exfalso;linarith only[o1,o2,o3,o8,t4,t5,hg,high.eq,q0,f9,f2]
              ·rcases splitMultiple53 hgap (by decide) (211) with g5|g5
               ·linarith only[o4,o1,o2,t4,t5,y9,y6,ut,yn,hg,la,high.eq,q0,f2,g5]
               ·linarith only[o4,o1,o2,o8,t4,t5,y9,y6,ut,yn,hg,la,high.eq,q0,g5]
         ·exfalso;linarith only[o1,o2,o3,o8,t4,t5,hg,high.eq,q0,q5,q8]
    ·linarith only[o4,o1,o6,o2,t4,t5,y9,y6,ut,yn,hmin,hg,q0,q1]
   ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q2,j1⟩|⟨q2,j1,j6,j4⟩|⟨q2,j1,j6,j4⟩|⟨q2,j1,j6,j4,f3⟩|⟨q2,j1,j6,j4,f3⟩
     ·rcases h.cash67 with q4|⟨q4,j2⟩
      ·exfalso;linarith only[q2,q4]
      ·linarith only[o4,o1,o3,t3,h.pay.floor,un,ay,hmin,lm,high.eq,high.w5,q3,q0,q1,j2]
     ·linarith only[o4,o1,o2,o3,t3,y6,ut,yn,hmin,high.eq,high.w2,q0,q1,j6,j4]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j2⟩|q4|⟨q4,j2,f1,j8⟩|⟨q4,j2,f1,j8⟩
      ·exfalso;linarith only[q2,q4]
      ·linarith only[o4,o1,t3,y6,ut,yn,hmin,lm,high.eq,q3,q0,q1,j1,j4,q4]
      ·linarith only[o4,o1,t3,y6,ut,ay,hmin,high.eq,q3,q0,q1,j1,j2,f1,j8]
      ·rcases step53 b (0) with q6|q6
       ·rcases step53 i (0) with q5|q5
        ·linarith only[o4,o1,y6,h.pay.floor,ut,ay,hmin,high.eq,high.w5,q3,q0,q1,j8,q6,q5]
        ·exfalso;linarith only[o1,q3,j1,q5]
       ·exfalso;linarith only[o1,t3,q3,j1,q6]
     ·linarith only[o4,o3,t3,y6,ut,ay,hmin,ie,lm,high.eq,high.w5,q3,q0,q1,j4]
     ·linarith only[o4,o3,t3,y6,ut,ay,hmin,ie,lm,high.eq,high.w5,q3,q0,q1,j4]
    ·linarith only[o1,o6,t4,t5,y9,y6,ut,yn,hmin,lm,la,high.eq,q3,q1,q7]
    ·linarith only[o1,o6,t4,t5,y9,y6,ut,yn,cm,hmin,lm,la,high.eq,q3,q1]
    ·linarith only[o1,o6,t4,t5,y9,y6,ut,yn,cm,hmin,lm,la,high.eq,q3,q7]
  ·rcases splitMultiple53 hb0 (by omega) (2) with q0|q0
   ·linarith only[o4,o1,o6,t4,t5,y9,y6,yn,hmin,hg,high.eq,q3,f7,g1,q0]
   ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q2,j1⟩|⟨q2,j1,j6,j4⟩|⟨q2,j1,j6,j4⟩|⟨q2,j1,j6,j4,f3⟩|⟨q2,j1,j6,j4,f3⟩
     ·exfalso;linarith only[y2,q2]
     ·linarith only[o4,o1,o6,t3,y6,ay,hmin,high.eq,high.w2,q3,f7,g1,q0,q1,j4]
     ·exfalso;linarith only[o1,o6,high.w2,q3,f7,j6]
     ·exfalso;linarith only[ie,high.w2,q3,f7,j1]
     ·exfalso;linarith only[ie,high.w2,q3,f7,j1]
    ·linarith only[o1,o6,t4,t5,y9,y6,ay,hmin,high.eq,high.w2,q3,f7,g1,q1,q7]
    ·linarith only[o1,o6,t4,t5,y9,y6,ay,cm,hmin,high.eq,high.w2,q3,f7,g1,q1]
    ·linarith only[o1,o6,t4,t5,y9,y6,yn,cm,hmin,high.eq,high.w2,q3,f7,g1,q7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x233p0r15
section ProofsLocalPay71PriceProofE6463x88y0r5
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
theorem pay71PriceProofE6463x88y0r5:EvenRules53 256 ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q0|⟨q0,j0,j9,f0,g6,g7⟩
   ·rcases step53 k (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.so,un,ut,ue,hg,hw,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,q0,q1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q3,q0,j9,f0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have o0:=h.q.he.1;have o1:=h.q.he.2;have o2:=h.q.hv.1;have o3:=h.q.hv.2;have o4:=h.q.hc;have o6:=h.q.hi;have t3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases step53 r (205) with q0|q0
   ·rcases splitGap53 h.q.hp (by decide) (102) with q1|q1
    ·rcases step53 i (0) with q2|q2
     ·linarith only[o2,h.b0,un,ut,cm,hg,la,high.eq,q3,q0,q1,q2]
     ·rcases splitGap53 h.q.hp (by decide) (101) with q4|q4
      ·exfalso;linarith only[o1,o2,o3,h.q.ha,h.b0,h.so,hg,high.eq,q3,q4]
      ·linarith only[o2,h.b0,h.so,un,ut,cm,hg,ie,q3,q2,q4]
    ·exfalso;linarith only[o0,q0,q1]
   ·rcases splitGap53 h.q.hp (by decide) (102) with q1|q1
    ·exfalso;linarith only[o1,q0,q1]
    ·linarith only[o6,o2,h.b0,h.so,un,ut,cm,hg,q3,q0,q1]
  ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q1,q7⟩|⟨q1,q7,f5,f6⟩|⟨q1,q7,f5,f6⟩|⟨q1,q7,f5,f6,g2⟩|⟨q1,q7,f5,f6,g2⟩
    ·rcases h.vCases with q2|⟨q2,j1,j6,j4,f3,g0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
       ·rcases step53 p (1665) with q5|q5
        ·rcases h.cash67 with q8|⟨q8,y3⟩
         ·exfalso;linarith only[q1,q8]
         ·exfalso;linarith only[o0,o2,ay,ie,lm,high.eq,q3,q0,q1,q4,q6,q5,y3]
        ·rcases step53 k (213) with q8|q8
         ·linarith only[o4,t3,ay,ie,lm,high.eq,q3,q0,q1,q2,q4,q6,q8]
         ·linarith only[o4,o0,o6,t3,ay,lm,high.eq,q0,q1,q2,q4,q6,q8]
       ·rcases splitGap53 h.q.hp (by decide) (86) with q5|q5
        ·linarith only[o4,t3,ya,ie,lm,high.w5,q3,q0,q1,q2,q4,q6,q5]
        ·rcases step53 k (213) with q8|q8
         ·exfalso;linarith only[o2,o3,ie,high.w5,q3,q0,q5,q8]
         ·linarith only[o4,o0,o6,t3,high.w5,q3,q0,q1,q2,q4,q8]
      ·rcases h.cash67 with q6|⟨q6,j3⟩
       ·exfalso;linarith only[q1,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
        ·rcases step53 p (1647) with q8|q8
         ·rcases step53 k (213) with q9|q9
          ·linarith only[o4,t3,un,ay,ie,lm,high.eq,q3,q0,q2,j3,q5,q8,q9]
          ·linarith only[o4,o0,o6,t3,un,ay,lm,high.eq,q0,q2,j3,q5,q8,q9]
         ·rcases step53 k (213) with q9|q9
          ·linarith only[o4,t3,un,ay,ie,lm,high.eq,q3,q0,q2,q4,q5,q9]
          ·linarith only[o4,o0,o6,t3,un,ay,lm,high.eq,q0,q2,q4,q5,q9]
        ·rcases splitGap53 h.q.hp (by decide) (86) with q8|q8
         ·rcases step53 w (343) with q9|q9
          ·linarith only[o4,o1,o6,t3,un,ya,hg,high.eq,q3,q2,q4,q5,q9]
          ·linarith only[o4,t3,un,ie,high.w5,q3,q0,q2,q4,q8,q9]
         ·rcases step53 k (213) with q9|q9
          ·exfalso;linarith only[o2,o3,ie,high.w5,q3,q0,q8,q9]
          ·linarith only[o4,o0,o6,t3,un,high.w5,q3,q0,q2,q4,q9]
     ·exfalso;linarith only[q1,f3]
    ·rcases h.vCases with q2|⟨q2,j1,j6,j4,f3,g0⟩
     ·linarith only[o4,o6,t3,y6,un,lm,high.eq,q3,q0,q7,f5,q2]
     ·linarith only[o4,o1,o6,t3,y6,un,high.eq,high.w2,q3,q0,q2,j1]
    ·rcases h.vCases with q2|⟨q2,j1,j6,j4,f3,g0⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j2⟩|q4|⟨q4,j2,f1,j8⟩|⟨q4,j2,f1,j8⟩
      ·exfalso;linarith only[q1,q4]
      ·linarith only[o4,o6,t3,y6,un,lm,high.eq,q3,q0,q7,q2,q4]
      ·linarith only[o4,o6,t3,y6,un,high.eq,q3,q0,q7,q2,j2,f1]
      ·rcases step53 k (213) with q6|q6
       ·exfalso;linarith only[o1,lm,high.eq,q3,q0,q7,q2,q6]
       ·linarith only[o4,o6,t3,y6,un,high.w5,q3,q0,q7,q2,q6]
     ·exfalso;linarith only[o1,o6,high.w2,f5,q2,j1]
    ·rcases h.vCases with q2|⟨q2,j1,j6,j4,f3,g0⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases step53 p (1666) with q6|q6
       ·rcases step53 k (213) with q5|q5
        ·linarith only[o4,t3,y6,un,ay,ie,lm,high.eq,q3,q0,q2,q4,q5]
        ·exfalso;linarith only[o0,o2,ay,ie,high.eq,high.w5,q0,f6,q4,q6,q5]
       ·rcases step53 k (213) with q5|q5
        ·linarith only[o4,t3,y6,un,ay,ie,lm,high.eq,q3,q0,q2,q4,q5]
        ·linarith only[o4,o0,o6,t3,y6,un,ay,lm,high.eq,q0,q2,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (86) with q6|q6
       ·rcases step53 w (343) with q5|q5
        ·exfalso;linarith only[ya,hg,high.eq,q7,q4,q6,q5]
        ·linarith only[o4,t3,y6,un,ie,high.w5,q3,q0,q2,q6,q5]
       ·rcases step53 k (213) with q5|q5
        ·exfalso;linarith only[o2,o3,ie,high.w5,q3,q0,q6,q5]
        ·linarith only[o4,o0,o6,t3,y6,un,high.w5,q3,q0,q2,q5]
     ·exfalso;linarith only[ie,high.w2,q7,q2,j1]
    ·rcases h.vCases with q2|⟨q2,j1,j6,j4,f3,g0⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases step53 p (1666) with q6|q6
       ·rcases step53 k (213) with q5|q5
        ·linarith only[o4,t3,y6,un,ay,ie,lm,high.eq,q3,q0,q2,q4,q5]
        ·exfalso;linarith only[o0,o2,ay,ie,high.eq,high.w5,q0,f6,q4,q6,q5]
       ·rcases step53 k (213) with q5|q5
        ·linarith only[o4,t3,y6,un,ay,ie,lm,high.eq,q3,q0,q2,q4,q5]
        ·linarith only[o4,o0,o6,t3,y6,un,ay,lm,high.eq,q0,q2,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (86) with q6|q6
       ·rcases step53 w (343) with q5|q5
        ·exfalso;linarith only[ya,hg,high.eq,q7,q4,q6,q5]
        ·linarith only[o4,t3,y6,un,ie,high.w5,q3,q0,q2,q6,q5]
       ·rcases step53 k (213) with q5|q5
        ·exfalso;linarith only[o2,o3,ie,high.w5,q3,q0,q6,q5]
        ·linarith only[o4,o0,o6,t3,y6,un,high.w5,q3,q0,q2,q5]
     ·exfalso;linarith only[ie,high.w2,q7,q2,j1]
   ·linarith only[o6,h.q.ha,t3,h.so,un,ut,lm,la,high.eq,high.w2,q0,j0]
   ·linarith only[o6,h.q.ha,t3,h.so,un,ut,lm,la,high.eq,high.w2,q0,j0]
   ·linarith only[o6,o2,t3,h.so,un,ut,cm,lm,la,high.eq,high.w2,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x88y0r5
