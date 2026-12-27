import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost701x89q3:MixRules62 .psi 32 ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ 18218297:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have o8:=h.q.hr;have o9:=h.q.ha;have t2:=h.limit;have t3:=h.cz;have t4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q7,f9,g9⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·rcases compatibleZero67x0 (mix) q3 (by decide) with ⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1,g3⟩
   ·linarith only[o5,o1,o7,o8,t4,t3,o0,y6,uk,ezr,erz,kwz,q7,g9,f1]
   ·linarith only[o5,o1,o7,o8,t4,o0,y6,uk,ezr,erz,kwz,q7,g9,f1,g3]
  ·rcases compatibleZero67x1 (mix) q3 (by decide) with ⟨q6,q4⟩|⟨q6,q4,j1⟩
   ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·linarith only[o5,o6,o1,o3,o8,o9,t4,t3,o0,ezr,erz,q3,q7,q4,q1,j5]
     ·linarith only[o5,o6,o1,o3,o4,h.so,t3,t2,o0,ut,q3,q7,q4,q1,q0,q5]
     ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[o5,o6,o1,o3,o8,t4,t3,ut,erz,q3,q7,q4,q0,j3,q9,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,o1,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2,j5]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,j3,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
     ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[o5,o6,o1,o8,t4,t3,y6,un,ezr,erz,q3,q7,q4,q1,q9,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j5]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
     ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,j3,q9]
     ·rcases h.alignedZero73 q0 q5 with ⟨q2,alignedPay⟩|⟨⟨q2,j5⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
      ·rcases alignedPay with q8|q8
       ·linarith only[o5,o6,o1,o8,t4,t3,y6,un,ezr,q3,q7,q4,q1,q9,q2,q8]
       ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q8]
      ·rcases alignedPay with q8|⟨q8,j7⟩
       ·linarith only[o5,o6,o1,o8,t4,t3,y6,un,ezr,q3,q7,q4,q1,q9,q2,q8]
       ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j7]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2]
      ·rcases alignedPay with q8|q8
       ·linarith only[o5,o6,o1,o8,t4,t3,y6,un,ezr,q3,q7,q4,q1,q9,q2,q8]
       ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q8]
      ·rcases alignedPay with q8|q8
       ·linarith only[o5,o6,o1,o8,t4,t3,y6,un,ezr,q3,q7,q4,q1,q9,q2,q8]
       ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q8]
     ·rcases h.vCases with q2|⟨q2,j5,j8,g5,g6,y1⟩
      ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,j7⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q1,q0,q9,q2,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
       ·rcases alignedPay with j2|⟨j2,f3⟩
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q1,q0,q9,q2,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,f3]
       ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q8]
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q1,q0,q9,q2,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q1,q0,q9,q2,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
       exfalso;linarith only[o1,o4,q3,q1,j3,q2,vr,vw]
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o5,o6,o1,o3,o8,t4,t3,o0,y9,av,ezr,erz,q3,q7,q4,q5]
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·linarith only[o5,o6,o1,o3,o4,o9,t4,t3,ezr,erz,az,q3,q7,q4,q1,j5]
     ·linarith only[o5,o6,o1,o4,t4,t3,t2,y6,un,uv,ezr,q3,q7,q4,q1,q5]
     ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[o5,o6,o1,o3,o8,t4,t3,ut,erz,q3,q7,q4,q0,j3,q9,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,o1,o4,o8,t4,t3,t2,y6,ut,ezr,erz,q3,q7,q4,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,j3,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
     ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[o5,o6,o1,o7,o8,t4,t3,y6,un,ezr,erz,q3,q7,q4,q9,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j5]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
     ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,j3,q9]
     ·rcases h.vCases with q2|⟨q2,j5,j8,g5,g6,y1⟩
      ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,j7⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q8,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
       ·rcases alignedPay with j2|⟨j2,f3⟩
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q0,q2,q8,j7,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,f3]
       ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q8]
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2,q8,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2,q8,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
       linarith only[o5,o6,o1,o7,t4,t3,y6,q3,q7,q4,q1,q9,q2,j5,y1,vr]
     ·rcases h.vCases with q2|⟨q2,j5,j8,g5,g6,y1⟩
      ·rcases h.alignedZero73 q0 q5 with ⟨q8,alignedPay⟩|⟨⟨q8,j7⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2,q8,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
       ·rcases alignedPay with j2|⟨j2,f3⟩
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2,j7,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,f3]
       ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q8]
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2,q8,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
       ·rcases alignedPay with j2|j2
        ·linarith only[o5,o6,o1,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2,q8,j2]
        ·linarith only[o5,o6,o1,o3,o4,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,j2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
       linarith only[o5,o6,o1,o7,t4,t3,y6,q3,q7,q4,q9,q2,j5,y1,vr,vw]
   ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·linarith only[o5,o6,o1,o3,o8,o9,t4,o0,ezr,erz,q3,q7,q4,j1,q1,j5]
     ·linarith only[o5,o6,o1,o3,o4,h.so,t2,o0,ut,q3,q7,q4,j1,q1,q0,q5]
     ·linarith only[o5,o6,o1,o3,o4,o8,t4,t2,ut,erz,q3,q7,q4,j1,q0,q9]
     ·linarith only[o5,o6,o1,o4,o8,t4,t2,y6,ut,ezr,erz,q3,q7,q4,j1,q9]
     ·linarith only[o5,o6,o1,o3,o4,o8,t4,ut,erz,q3,q7,q4,j1,q0,j3,q9]
     ·linarith only[o5,o6,o1,o4,o8,t4,t2,ut,ezr,q3,q7,q4,j1,q1,q0,q9]
     ·linarith only[o5,o6,o1,o4,t4,t2,y6,un,ezr,erz,q3,q7,q4,j1,q1,q9]
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o5,o6,o1,o3,o8,t4,o0,y9,av,ezr,erz,q3,q7,q4,j1,q5]
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩
     ·linarith only[o5,o6,o1,o3,o4,t4,av,ezr,erz,az,q3,q7,q4,j1,q1,q5]
     ·linarith only[o5,o6,o1,o4,t4,t2,y6,un,uv,ezr,q3,q7,q4,j1,q1,q5]
     ·linarith only[o5,o6,o1,o3,o4,o8,t4,t2,ut,erz,q3,q7,q4,j1,q0,q9]
     ·linarith only[o5,o6,o1,o4,o8,t4,t2,y6,ut,ezr,erz,q3,q7,q4,j1,q9]
     ·linarith only[o5,o6,o1,o3,o4,o8,t4,ut,erz,q3,q7,q4,j1,q0,j3,q9]
     ·linarith only[o5,o6,o1,o4,t4,t2,y6,un,ezr,erz,q3,q7,q4,j1,q1,q9]
     ·linarith only[o5,o6,o1,o4,t4,t2,y6,un,ezr,erz,q3,q7,q4,j1,q1,q9]
  ·obtain ⟨q6,q4⟩:=compatibleZero67x2 (mix) q3 (by decide)
   rcases h.fix with q1|⟨q1,j4,f0⟩
   ·rcases h.noGPay with q0|⟨q0,q5⟩|q0
    ·linarith only[o5,o6,o1,o3,o4,t4,t3,o0,ut,erz,az,q3,q7,q4,q1,q0]
    ·exfalso;linarith only[q1,q0]
    ·linarith only[o5,o6,o1,o3,o4,o8,o9,t4,t3,ut,erz,q3,q7,q4,q1,q0]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[o5,o6,o1,o3,o4,o8,o9,t4,t3,y9,ezr,erz,q3,q7,q4,q5]
  ·rcases h.fix with q6|⟨q6,q4,j1⟩
   ·obtain ⟨q1,j4⟩:=compatibleZero67x3 (mix) q3 (by decide)
    linarith only[o5,o6,o1,o3,o4,o8,t4,t3,ut,rb,erz,q3,q7,q6,j4]
   ·rcases h.cash67 with q1|⟨q1,j4⟩
    ·exfalso;linarith only[q6,q1]
    ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q3 (by decide)
     linarith only[o5,o6,o1,o3,o4,o8,o9,t4,t3,y9,ezr,erz,q3,q7,j4,q5]
  ·rcases compatibleZero67x4 (mix) q3 (by decide) with ⟨q6,q4,j1⟩|⟨q6,q4,j1⟩|⟨q6,q4⟩
   ·linarith only[o5,o6,o1,o4,t4,t3,o0,ut,uv,uk,kz,kwz,q3,q7,j1]
   ·linarith only[o5,o6,o1,o4,t4,o0,ut,uv,uk,kz,kwz,q3,q7,q4,j1]
   ·linarith only[o5,o6,o1,o4,t4,t3,o0,ut,uv,uk,kz,kwz,q7,q6,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o3:=h.q.hv.1;have o6:=h.q.hL;have o7:=h.q.hi;have o9:=h.q.ha;have t3:=h.cz;have t4:=h.bi;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f9⟩|⟨q3,q7,f9⟩|⟨q3,q7⟩
  ·rcases hf with q6|q6
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q1,j4⟩|⟨q1,j4,f0⟩
    ·linarith only[o6,o7,h.q.hv.2,h.q.hK,t4,t6,t3,o0,y6,uk,cm,hg,ie,q7,q6,j4]
    ·linarith only[o6,o1,o7,t4,t6,t3,o0,um,ut,cm,hg,ie,q7,q6,q1,f0]
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q1,j4⟩|⟨q1,j4,f0⟩
    ·linarith only[o6,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,cm,hg,q3,q7,q6,j4]
    ·linarith only[o6,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,cm,hg,q3,q7,q6,f0]
  ·rcases h.far1 hg more q3 with q6|q6
   ·obtain ⟨q1,j4,f0⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
    rcases hf with q0|q0
    ·linarith only[o6,o1,o7,t4,t6,t3,o0,um,ut,cm,hg,ie,q3,q7,f0,q0]
    ·linarith only[o6,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,cm,hg,q3,q7,f0,q0]
   ·rcases hf with q1|q1
    ·rcases h.bucket hg with q0|⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q6,q0]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,t4,t6,t3,o0,um,ut,ie,q3,q7,q6,q1,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,t4,t6,t3,o0,um,ut,ie,q3,q7,q1,q0,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,t4,t6,t3,o0,um,ut,ie,q3,q7,q1,q0,q5,j8]
    ·rcases h.bucket hg with q0|⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q6,q0]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,q3,q7,q6,q1,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,q3,q7,q1,q0,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,q3,q7,q1,q0,q5,j8]
  ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q6,q4,j1⟩|⟨q6,q4⟩
   ·linarith only[o1,o7,t4,t6,t3,o0,um,ut,cm,hg,ie,gr,q3,f9,q4,j1]
   ·linarith only[o6,o7,t4,t3,y9,um,ut,uv,av,cm,hg,ie,gr,hw,f9,q6,q4]
  ·obtain ⟨q6,q4⟩:=compatibleFar67x3 (costs53 mix hp) q3 (by decide)
   linarith only[o6,o7,t4,t3,y9,um,ut,uv,av,cm,ie,gr,her,hw,q3,f9,q4]
  ·obtain ⟨q6,q4⟩:=compatibleFar67x4 (costs53 mix hp) q3 (by decide)
   linarith only[o6,o7,t4,t3,y9,um,ut,uv,av,cm,ie,gr,her,hw,q3,q7,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have o0:=h.pay.pos;have o1:=h.q.he.1;have o3:=h.q.hv.1;have o5:=h.q.hc;have o7:=h.q.hi;have o9:=h.q.ha;have t3:=h.cz;have t4:=h.bi;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn2 j0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,hg,hs,hL,wax1,q6,q0,q5]
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t6,t3,o0,um,ut,hg,ie,hs,hL,wax0,wax1,q1,q5]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t6,t3,o0,um,ut,hg,ie,hs,hL,wax1,q6,q0,q5]
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t6,t3,o0,um,ut,hg,ie,hs,hL,wax1,q6,q0,q5]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,hg,hs,wax1,wax3,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t6,t3,o0,um,ut,hg,ie,hs,wax0,wax1,wax3,q1,q9]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t6,t3,o0,um,ut,hg,ie,hs,wax1,wax3,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t6,t3,o0,um,ut,hg,ie,hs,wax1,wax3,q6,q0,q9]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,hg,hs,wax1,wax3,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,hg,hs,wax1,wax3,q6,q0,q9]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t6,t3,o0,y6,av,hg,hs,wax0,wax1,wax3,q1,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t6,t3,o0,um,ut,hg,ie,hs,wax1,wax3,q6,q0,q9]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,o9,t4,t6,t3,o0,y6,un,ur,ie,hs,lmu2,j0,wax2,q6,j3]
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,o9,t4,t6,t3,o0,y6,un,ur,ie,hs,lmu2,j0,wax2,q6,j3]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,o9,t4,t6,t3,o0,y6,un,ur,ie,hs,lmu,j0,wax2,q1,j3]
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,t4,t6,t3,o0,y6,un,ur,ie,hs,j0,wax0,wax2,j3]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q6|q6
   ·rcases nu with q1|q1
    ·linarith only[o1,o7,o3,o9,t4,t6,t3,o0,y6,av,cm,hs,hL,lmu2,j0,y2,y,q6,q1]
    ·linarith only[o1,o7,o9,t4,t6,t3,o0,y6,av,ur,cm,ie,hs,lmu2,j0,y2,y,q6,q1]
   ·rcases nu with q1|q1
    ·linarith only[o1,o7,o3,o9,t4,t6,t3,o0,y6,av,uk,cm,hs,lmu,j0,y2,y,q6,q1]
    ·linarith only[o1,o7,t4,t6,t3,o0,y6,ur,cm,ie,hs,rv,lmu2,j0,y2,y,q6,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have o9:=h.q.ha;have t3:=h.cz;have t4:=h.bi;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5⟩
  ·have extra:=mainY j0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o3,o4,o9,t5,t6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o3,o4,o9,t5,t6,hg,hw,high.eq,wax0]
   ·obtain ⟨q6,q4,j1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[o5,o3,t5,t6,t3,o0,y6,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j1]
   ·obtain ⟨q6,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
    ·rcases step53 r (28) with q0|q0
     ·exfalso;linarith only[o3,o4,o9,t5,t6,hg,high.eq,wax0,q0]
     ·linarith only[o5,o6,o3,t5,t6,t3,o0,ut,av,hg,la,high.eq,wax0,wax1,q4,q1,q0]
    ·rcases h.uCases with q0|⟨q0,q5,j3,q9,g0⟩
     ·linarith only[o5,o6,o1,o7,t4,t6,t3,o0,y6,ie,j0,wax0,wax1,q4,q1,q0]
     ·rcases step53 r (30) with q2|q2
      ·exfalso;linarith only[o3,t5,t6,hg,ie,high.eq,wax0,q1,j3,q2]
      ·linarith only[o5,o6,o1,o7,t4,t6,t3,o0,uv,j0,wax0,wax1,q4,q0,q5,q2]
   ·obtain ⟨q6,q4,j1,f1⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[o5,o1,o7,o3,t5,t6,t3,o0,y6,av,hg,la,high.eq,wax0,wax1,wax3,f1]
   ·obtain ⟨q6,q4,j1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exfalso;linarith only[o2,o3,o4,o9,t5,t6,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[o3,o9,t5,t6,hg,ie,high.eq,wax0,q1,q0]
    ·rcases h.uCases with q0|⟨q0,q5,j3,q9,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
      ·rcases h.vCases with q8|⟨q8,j7,f6,f8,y0,y3⟩
       ·linarith only[o5,o6,o7,t5,t3,o0,y6,hg,la,high.eq,wax0,wax2,j1,q1,q0,q2,q8]
       ·exfalso;linarith only[o2,hg,high.eq,wax0,q2,j7,f8]
      ·rcases step53 w (42) with q8|q8
       ·linarith only[o5,o6,o1,o7,t4,t3,o0,y6,ie,j0,wax0,wax2,j1,q0,q2,q8]
       ·rcases step53 k (21) with j2|j2
        ·linarith only[o5,o6,o3,t5,t6,t3,o0,y6,ie,j0,wax0,wax2,j1,q0,q2,j2]
        ·linarith only[o5,o6,o7,t4,t6,t3,o0,y6,ie,j0,wax0,wax2,j1,q0,q8,j2]
     ·rcases step53 k (21) with q2|q2
      ·rcases step53 e (0) with q8|q8
       ·exfalso;linarith only[o3,t5,t6,hg,ie,high.eq,wax0,j3,q2,q8]
       ·linarith only[o5,o6,o3,t5,t6,t3,o0,um,hg,high.eq,wax0,wax2,j1,q5,j3,q2,q8]
      ·rcases h.fix with q8|⟨q8,j7,f6⟩
       ·exfalso;linarith only[q5,q8]
       ·rcases h.cash67 with j2|⟨j2,f3⟩
        ·exfalso;linarith only[q5,j2]
        ·rcases step53 r (24) with j6|j6
         ·exfalso;linarith only[hg,high.eq,wax0,j3,q2,j6]
         ·linarith only[o5,o6,o1,o7,t4,t3,o0,um,high.eq,j0,wax0,wax2,j1,q2,j7,f3,j6]
   ·obtain ⟨q6,q4,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9,g1⟩|⟨q1,j4,f0,j9,g1⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
      ·linarith only[o5,o2,o3,o9,t4,t3,o0,av,lm,high.w2,j0,wax0,wax1,wax2,j1,q5,q2]
      ·rcases h.uCases with q8|⟨q8,j7,f6,f8,y0⟩
       ·rcases splitGap53 h.modT (by decide) (10) with j2|j2
        ·rcases step53 p (18) with j6|j6
         ·rcases step53 a (1) with f2|f2
          ·exfalso;linarith only[o1,o7,un,high.eq,j0,wax0,q5,q2,j2,j6,f2]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f4|f4
           ·exfalso;linarith only[ay,f2,f4]
           ·rcases step53 k (26) with f7|f7
            ·exfalso;linarith only[o3,un,ie,lm,high.eq,high.w5,j0,wax0,q5,j2,j6,f7]
            ·linarith only[o5,o1,o7,t4,t3,ie,high.eq,j0,wax0,wax1,wax2,j1,q5,q8,j2,j6,f7]
         ·rcases step53 k (26) with f2|f2
          ·linarith only[o5,o3,t4,t3,ie,high.eq,high.w5,j0,wax0,wax1,wax2,j1,q5,q2,q8,j2,f2]
          ·linarith only[o5,o1,o7,t4,t3,ie,high.eq,j0,wax0,wax1,wax2,j1,q5,q2,q8,j2,f2]
        ·rcases step53 k (26) with j6|j6
         ·linarith only[o5,o3,t4,t3,o0,ie,high.eq,high.w5,j0,wax0,wax1,wax2,j1,q5,q2,q8,j6]
         ·rcases step53 T (46) with f2|f2
          ·rcases splitGap53 h.modT (by decide) (11) with f4|f4
           ·linarith only[o5,o1,o7,t4,t3,ie,high.eq,j0,wax0,wax1,wax2,j1,q5,q2,q8,j6,f4]
           ·exfalso;linarith only[un,f2,f4]
          ·rcases splitGap53 h.modT (by decide) (11) with f4|f4
           ·exfalso;linarith only[q8,f2,f4]
           ·linarith only[o5,o1,o7,t4,t3,y9,ie,high.eq,j0,wax0,wax1,wax2,j1,q2,q8,j6,f4]
       ·rcases splitGap53 h.q.hp (by decide) (11) with j2|j2
        ·linarith only[o5,t4,t3,o0,uv,ie,lm,high.eq,j0,wax0,wax1,wax2,j1,q5,q8,f6,j2]
        ·linarith only[o5,o1,t4,t3,y9,uv,ie,high.eq,high.w5,j0,wax0,wax1,wax2,j1,q5,q8,j2]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[o5,o2,o3,t4,t3,ut,ie,high.eq,high.w2,j0,wax0,wax1,wax2,j1,q1,j9,q0]
     ·rcases step53 p (79) with q2|q2
      ·rcases h.vCases with q8|⟨q8,j7,f6,f8,y0,y3⟩
       ·linarith only[o5,t4,t3,ut,ie,high.eq,j0,wax0,wax1,wax2,j1,q1,j4,j9,q0,q2,q8]
       ·exfalso;linarith only[o4,ie,high.eq,j0,wax0,j9,q0,q2,q8,j7]
      ·linarith only[o5,o1,o7,t4,t3,ut,ie,high.eq,j0,wax0,wax1,wax2,j1,q1,j4,q0,q2]
    ·rcases h.vCases with q0|⟨q0,q5,j3,q9,g0,g7⟩
     ·linarith only[o5,o7,o9,t4,t3,ut,lm,high.eq,j0,wax0,wax1,wax2,j1,q1,j4,j9,q0]
     ·exfalso;linarith only[o2,o7,high.w2,f0,q0,q5]
    ·linarith only[o5,o1,o3,t4,t3,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,j1,q1,j4,j9]
    ·linarith only[o5,o1,o3,t4,t3,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,j1,q1,j4,j9]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q6,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9,g1⟩|⟨q1,j4,f0,j9,g1⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exfalso;linarith only[q1,q0]
      ·linarith only[o5,o6,o1,o7,t4,t3,y9,av,ie,lm,high.eq,high.w2,j0,wax0,y7,q4,q5]
     ·linarith only[o5,o6,o1,o3,t4,t3,ut,ie,high.eq,high.w2,j0,wax0,y7,q4,q1,j4,j9]
     ·linarith only[o5,o6,o7,t4,t3,ut,ie,lm,high.w2,high.w5,j0,wax0,y7,q4,q1,j4,j9]
     ·linarith only[o5,o6,o1,o3,t4,t3,ut,ie,lm,high.eq,j0,wax0,y7,q4,q1,j4,j9]
     ·linarith only[o5,o6,o1,o3,t4,t3,ut,ie,lm,high.eq,j0,wax0,y7,q4,q1,j4,j9]
    ·rcases h.mains60 high with ⟨q6,q4⟩|⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1,g3⟩|⟨q6,q4,j1,f1,g3⟩
     ·rcases h.cash67 with q1|⟨q1,j4⟩
      ·exfalso;linarith only[q6,q1]
      ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[o5,o6,o1,o7,t4,t3,y9,av,ie,lm,high.eq,high.w2,j0,wax1,ge8,j4,q5]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,o1,o3,t4,t3,ut,ie,high.eq,high.w2,j0,wax1,ge8,q6,q4,f1,j4]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,o7,t4,t3,ut,ie,lm,high.w2,high.w5,j0,wax1,ge8,q6,q4,f1,j4]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,o1,o3,t4,t3,ut,ie,lm,high.eq,j0,wax1,ge8,q6,q4,f1,j4]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,o1,o3,t4,t3,ut,ie,lm,high.eq,j0,wax1,ge8,q6,q4,f1,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q6|⟨q6,q4⟩|q6
   ·linarith only[o6,o1,o7,o3,t5,t6,t3,o0,y6,av,la,high.eq,j0,f5,y,y2,q6]
   ·linarith only[o1,o7,o3,t5,t6,t3,o0,y6,av,la,high.eq,j0,f5,y,y2,q6,q4]
   ·rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9,g1⟩|⟨q1,j4,f0,j9,g1⟩
    ·linarith only[o6,o1,o7,t4,t3,o0,av,ie,lm,high.eq,high.w2,j0,f5,y,y2,q6,j4]
    ·linarith only[o6,o1,o3,t4,t3,ut,ie,high.eq,high.w2,j0,f5,y,y2,q6,q1,j4,j9]
    ·linarith only[o6,o7,t4,t3,o0,ut,lm,high.eq,high.w2,j0,f5,y,y2,q6,q1,j4,j9]
    ·linarith only[o6,o1,o3,t4,t3,ut,ie,lm,high.eq,j0,f5,y,y2,q6,q1,j4,j9]
    ·linarith only[o6,o1,o3,t4,t3,ut,ie,lm,high.eq,j0,f5,y,y2,q6,q1,j4,j9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q6|⟨q6,q4,j1⟩|q6
   ·linarith only[o6,o1,o7,o3,t5,t6,t3,o0,y6,av,la,high.eq,j0,f5,y,y2,q6]
   ·linarith only[o1,o7,t4,t6,t3,o0,y6,av,lm,la,high.eq,high.w2,j0,f5,y,y2,q4]
   ·linarith only[o6,o1,t4,t3,y6,y9,un,av,ie,lm,high.eq,high.w2,j0,f5,y,y2,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[o6,o1,o7,t4,t6,t3,o0,y6,av,cm,lm,la,high.eq,high.w2,f5,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost701x105q0:MixRules62 .aux 32 ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have o8:=h.q.hr;have t0:=h.q.hX;have t2:=h.limit;have t3:=h.cz;have t4:=h.bi;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q7,f9,g9⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·rcases compatibleZero67x0 (mix) q3 (by decide) with ⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1,g3⟩
   ·linarith only[o5,o7,t4,t3,o0,y6,un,ue,ezr,erz,kz,q3,q7,f9,g9,f1]
   ·linarith only[o5,o7,t4,o0,y6,un,ue,ezr,erz,kz,q3,q7,f9,g9,f1,g3]
  ·rcases compatibleZero67x1 (mix) q3 (by decide) with ⟨q6,q4⟩|⟨q6,q4,j1⟩
   ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,o0,av,ezr,erz,q3,q7,q4,q1,j5]
     ·linarith only[o5,o6,t0,o3,o4,t6,t3,t2,o0,ut,ez,q3,q7,q4,q1,q0,q5]
     ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,q9]
     ·linarith only[o5,o6,t0,o3,t4,t3,t2,y6,un,ez,ezr,erz,q3,q7,q4,q1,q9]
     ·linarith only[o5,o6,t0,o3,o8,t4,t3,ut,ezr,erz,q3,q7,q4,q1,q0,j3,q9]
     ·rcases h.zero66 with q2|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·rcases h.vCases with q8|⟨q8,j7,f6,f8,y0,y3⟩
       ·rcases h.zero67 with j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q5,j2]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,j2]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,f3]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,ut,erz,q3,q7,q4,q1,q0,q9,j2]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,j2]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,j2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        exfalso;linarith only[o1,o4,q3,q1,j3,q8,vr,vw]
      ·linarith only[o5,o6,t0,o4,t4,t3,ut,ez,erz,q3,q7,q4,q1,q0,j3,q9,q2]
     ·rcases h.zero66 with q2|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·rcases h.vCases with q8|⟨q8,j7,f6,f8,y0,y3⟩
       ·rcases h.zero67 with j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q5,j2]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,j2]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,f3]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,ut,erz,q3,q7,q4,q1,q0,q9,j2]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,j2]
        ·linarith only[o5,o6,t0,o1,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q1,q0,j2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        exfalso;linarith only[o1,o4,q3,q1,j3,q8,vr,vw]
      ·linarith only[o5,o6,t0,o4,t4,t3,ut,ez,erz,q3,q7,q4,q1,q0,j3,q9,q2]
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,y9,av,ezr,erz,q3,q7,q4,q5]
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,av,ezr,erz,q3,q7,q4,q1,j5]
     ·linarith only[o5,o6,t0,o2,o7,t4,t3,t2,y6,un,ez,ezr,q3,q7,q4,q1,q5]
     ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q9]
     ·rcases h.zero66 with q2|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,j7⟩|q8|q8|q8
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[q5,q8]
       ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q8]
       ·linarith only[o5,o6,t0,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2,j7]
       ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,ut,erz,q3,q7,q4,q0,j3,q8]
       ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q8]
       ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q8]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,j7⟩|q8|q8|q8
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[q5,q8]
       ·linarith only[o5,o6,t0,o7,o3,t4,t3,y6,un,ezr,erz,q3,q7,q4,q9,q2,q8]
       ·linarith only[o5,o6,t0,o7,o3,o8,t4,t3,re,ut,erz,q3,q7,q4,q0,q2,j7]
       ·linarith only[o5,o6,t0,o1,o3,o8,h.q.ha,t4,t3,ut,erz,q3,q7,q4,q0,q9,q8]
       ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,ut,erz,q3,q7,q4,q0,q2,q8]
       ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,ut,erz,q3,q7,q4,q0,q2,q8]
     ·linarith only[o5,o6,t0,o3,h.q.ha,t4,t3,ut,ue,ezr,erz,q3,q7,q4,q0,j3,q9]
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,t0,o7,o3,o8,t4,t3,t2,re,ut,erz,q3,q7,q4,q0,j5]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,t0,o7,o3,o8,t4,t3,t2,re,ut,erz,q3,q7,q4,q0,j5]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,ut,erz,q3,q7,q4,q0,q9,q2]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
      ·linarith only[o5,o6,t0,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q7,q4,q0,q2]
   ·linarith only[o5,o6,t0,o3,h.q.ha,t4,o0,y6,y9,un,ezr,erz,hz.hw,q3,q7,q4,j1]
  ·obtain ⟨q6,q4⟩:=compatibleZero67x2 (mix) q3 (by decide)
   linarith only[o5,o6,t0,o1,o3,o8,t4,t3,y9,av,rb,ez,ezr,erz,q3,q7,q4]
  ·rcases h.fix with q6|⟨q6,q4,j1⟩
   ·obtain ⟨q1,j4⟩:=compatibleZero67x3 (mix) q3 (by decide)
    linarith only[o5,o6,t0,o1,o3,o8,t4,t3,ut,rb,ez,erz,q3,q7,q6,j4]
   ·rcases h.cash67 with q1|⟨q1,j4⟩
    ·exfalso;linarith only[q6,q1]
    ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q3 (by decide)
     linarith only[o5,o6,t0,o1,o3,o8,h.q.ha,t4,t3,y9,ur,ezr,erz,q3,q7,j4,q5]
  ·rcases compatibleZero67x4 (mix) q3 (by decide) with ⟨q6,q4,j1⟩|⟨q6,q4,j1⟩|⟨q6,q4⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
    ·exfalso;linarith only[o3,ez,kwz,q3,q1]
    ·rcases h.vCases with q0|⟨q0,q5,j3,q9,g0,g7⟩
     ·rcases h.uCases with q2|⟨q2,j5,j8,g5,g6⟩
      ·rcases h.zeros60 with ⟨q8,j7⟩|⟨q8,j7⟩|⟨q8,j7,f6,f8⟩|⟨q8,j7,f6,f8⟩|⟨q8,j7,f6,f8⟩|⟨q8,j7,f6,f8⟩|⟨q8,j7,f6,f8⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j2|j2
        ·exfalso;linarith only[q2,q8,j2]
        ·rcases step53 w (0) with j6|j6
         ·linarith only[o5,o6,o7,t4,t3,o0,kwz,q7,q6,q4,j1,q1,q0,q2,j2,j6]
         ·linarith only[o5,o6,o2,o3,h.b0,t6,t3,o0,ez,q3,q7,q4,j1,q2,j2,j6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j2|j2
        ·rcases step53 r (8) with j6|j6
         ·linarith only[o5,o6,o7,h.q.hK,t4,t3,o0,y6,q3,q7,q4,j1,q1,q0,q2,j6]
         ·linarith only[o5,o6,o2,o7,t4,t3,o0,y6,ay,q7,q6,q4,j1,q0,q2,j7,j2,j6]
        ·rcases step53 w (0) with j6|j6
         ·linarith only[o5,o6,o7,t4,t3,o0,y6,kwz,q7,q6,q4,j1,q1,q0,q2,j6]
         ·linarith only[o5,o6,o2,o3,h.b0,t6,t3,o0,y6,ez,q3,q7,q4,j1,q2,j6]
       ·linarith only[o5,o6,o2,o7,h.b0,t6,t3,o0,y6,q3,q7,q4,j1,q0,q2,j7,f6]
       ·linarith only[o5,o6,o2,o7,h.b0,t6,t3,o0,y6,q3,q7,q4,j1,q0,q2,j7,f6]
       ·linarith only[o5,o6,o2,o7,h.b0,t6,t3,o0,y6,q3,q7,q4,j1,q0,q2,j7,f6]
       ·linarith only[o5,o6,o2,o7,h.b0,t6,t3,y6,q3,q7,q4,j1,q0,q2,j7,f6,f8]
       ·linarith only[o5,o6,o2,o7,h.b0,t6,t3,y6,q3,q7,q4,j1,q0,q2,j7,f6,f8]
      ·rcases h.fix with q8|⟨q8,j7,f6⟩
       ·exfalso;linarith only[j5,q8]
       ·rcases h.cash67 with j2|⟨j2,f3⟩
        ·exfalso;linarith only[j5,j2]
        ·rcases step53 T (10) with j6|j6
         ·linarith only[o5,o6,o2,o7,t4,t3,uk,q3,q7,q4,j1,q1,q0,q2,j8,f3,j6]
         ·rcases splitGap53 h.modT (by decide) (2) with f2|f2
          ·exfalso;linarith only[um,j6,f2]
          ·linarith only[o5,o6,o2,o7,t4,t3,o0,uk,q3,q7,q4,j1,q1,q0,q2,f2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o5,o6,o7,t4,t3,o0,y6,kz,q3,q7,q4,j1,q1,q0,g7,ve]
   ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
    ·exfalso;linarith only[o3,ez,kwz,q3,q1]
    ·linarith only[o5,o6,t0,o7,t4,o0,ut,uv,uk,ez,kz,q3,q7,q4,j1,q1]
   ·linarith only[o5,o6,t0,o2,o7,t4,t3,o0,ut,uk,ez,kz,kwz,q7,q6,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o3:=h.q.hv.1;have o6:=h.q.hL;have o7:=h.q.hi;have o9:=h.q.ha;have t0:=h.q.hX;have t3:=h.cz;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f9⟩|⟨q3,q7,f9⟩|⟨q3,q7⟩
  ·rcases hf with q6|q6
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q1,j4⟩|⟨q1,j4,f0⟩
    ·linarith only[o6,t0,o7,t5,t6,t3,o0,y6,un,uv,uk,cm,hg,ie,q7,q6,j4]
    ·linarith only[o6,t0,o1,o7,t5,t6,t3,o0,ut,uv,cm,hg,ie,q7,q6,q1,f0]
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q1,j4⟩|⟨q1,j4,f0⟩
    ·linarith only[o6,t0,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,cm,hg,q3,q7,q6,j4]
    ·linarith only[o6,t0,o1,o7,o3,t5,t6,t3,o0,y6,un,av,cm,hg,q3,q7,q6,f0]
  ·rcases h.far1 hg more q3 with q6|q6
   ·obtain ⟨q1,j4,f0⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
    rcases hf with q0|q0
    ·linarith only[o6,o1,o7,t5,t6,t3,o0,ut,uv,cm,hg,ie,q3,q7,q6,f0,q0]
    ·linarith only[o6,o1,o7,o3,t5,t6,t3,o0,y6,un,av,cm,hg,q3,q7,q6,f0,q0]
   ·rcases hf with q1|q1
    ·rcases h.bucket hg with q0|⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q6,q0]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,t0,o1,o7,t5,t6,t3,o0,ut,uv,ie,q3,q7,q6,q1,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,t0,o1,o7,t5,t6,t3,o0,ut,uv,ie,q3,q7,q1,q0,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,t0,o1,o7,t5,t6,t3,o0,ut,uv,ie,q3,q7,q1,q0,q5,j8]
    ·rcases h.bucket hg with q0|⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q6,q0]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,t0,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,q3,q7,q6,q1,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,t0,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,q3,q7,q1,q0,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,t0,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,q3,q7,q1,q0,q5,j8]
  ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q6,q4,j1⟩|⟨q6,q4⟩
   ·rcases hf with q1|q1
    ·linarith only[t0,o1,o7,t5,t6,t3,o0,ut,uv,cm,hg,ie,q3,f9,q4,j1,q1]
    ·linarith only[t0,o1,o7,o9,t5,t3,o0,y6,un,av,cm,hg,ef,q3,f9,q4,j1,q1]
   ·linarith only[o6,t0,o7,h.q.hv.2,h.bi,t3,y6,y9,uv,av,cm,ie,gr,her,hw,f9,q6,q4]
  ·obtain ⟨q6,q4⟩:=compatibleFar67x3 (costs53 mix hp) q3 (by decide)
   linarith only[o6,t0,o7,h.q.hv.2,h.bi,t3,y6,y9,uv,av,cm,ie,gr,her,hw,q3,f9,q4]
  ·obtain ⟨q6,q4⟩:=compatibleFar67x4 (costs53 mix hp) q3 (by decide)
   linarith only[o6,t0,o7,h.q.hv.2,h.bi,t3,y6,y9,uv,av,cm,ie,gr,her,hw,q3,q7,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have o0:=h.pay.pos;have o1:=h.q.he.1;have o3:=h.q.hv.1;have o5:=h.q.hc;have o7:=h.q.hi;have o9:=h.q.ha;have t3:=h.cz;have t4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn2 j0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,hL,hX,wax1,q6,q0,q5]
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,q1,q5]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,hL,hX,wax1,q6,q0,q5]
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,hL,hX,wax1,q6,q0,q5]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,wax1,wax2,wax3,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q1,q9]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,wax1,wax2,wax3,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,wax1,wax2,wax3,q6,q0,q9]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,wax1,wax2,wax3,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,wax1,wax2,wax3,q6,q0,q9]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,wax1,wax2,wax3,q6,q0,q9]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,o9,h.q.hs,t4,t3,o0,y6,av,hg,hk,hs,rv,lmu2,xmu2,wax2,q6,j3]
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,o9,h.q.hs,t4,t3,o0,y6,av,hg,hk,hs,rv,lmu2,xmu2,wax2,q6,j3]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,o9,h.q.hs,t4,t3,o0,y6,av,hg,hk,hs,rv,lmu,xmu,wax2,q1,j3]
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uk,ur,hk,hs,rv,j0,wax0,wax1,wax2,j3]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q6|q6
   ·rcases nu with q1|q1
    ·linarith only[o1,o7,o3,o9,t4,t3,o0,y6,av,cm,hk,hs,hX,lmu2,xmu2,j0,y2,y,q6,q1]
    ·linarith only[o1,o7,o3,o9,t4,t3,o0,y6,av,cm,hk,hs,lmu2,xmu2,xmu,j0,y2,y,q6,q1]
   ·rcases nu with q1|q1
    ·linarith only[o1,o7,o9,h.q.hs,t4,t3,o0,y6,un,av,cm,hk,hs,lmu,xmu,j0,y2,y,q6,q1]
    ·rcases h.bucket hg with q0|⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[j0,q0]
     ·linarith only[o1,o7,t4,t3,o0,ut,ur,ie,hk,hs,rv,lmu2,xmu2,j0,y2,y,q6,q1,q5]
     ·rcases nearDiv53 nuq2 with q2|⟨q2,j5⟩
      ·linarith only[o1,o7,t4,t3,o0,ut,uv,ie,hk,hs,lmu2,xmu2,y2,y,q6,q1,q0,q5,q2]
      ·linarith only[o1,o7,t4,t3,o0,ut,uk,ur,hk,hs,rv,xmu2,y2,y,q1,q0,q5,q2,j5]
     ·linarith only[o1,o7,t4,t3,o0,ut,ur,cm,ie,hk,hs,rv,lmu2,xmu2,y2,y,q6,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have o9:=h.q.ha;have t0:=h.q.hX;have t3:=h.cz;have t4:=h.bi;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5⟩
  ·have extra:=mainY j0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o3,o4,o9,t5,t6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o3,o4,o9,t5,t6,hg,hw,high.eq,wax0]
   ·obtain ⟨q6,q4,j1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[o5,t0,o3,o9,t5,t6,t3,o0,y6,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j1]
   ·obtain ⟨q6,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    linarith only[o5,o6,t0,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,hg,high.eq,wax0,wax1,q4]
   ·obtain ⟨q6,q4,j1,f1⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[o5,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,hg,high.eq,wax0,wax1,wax2,wax3,f1]
   ·obtain ⟨q6,q4,j1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exfalso;linarith only[o2,o3,o4,o9,t5,t6,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[o3,o9,t5,t6,hg,ie,high.eq,wax0,q1,q0]
    ·rcases h.vCases with q0|⟨q0,q5,j3,q9,g0,g7⟩
     ·rcases h.uCases with q2|⟨q2,j5,j8,g5,g6⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
       ·linarith only[o5,o6,o7,t5,t3,o0,y6,hg,la,high.eq,wax0,wax1,wax2,j1,q1,q0,q2,q8]
       ·linarith only[o5,o6,o1,o7,t5,t6,t3,o0,y6,j0,wax0,wax1,wax2,j1,q0,q2,q8]
      ·linarith only[o5,o6,o1,o7,o3,t5,t6,t3,o0,um,hg,high.eq,wax0,wax1,wax2,j1,j5,j8]
     ·linarith only[o5,o6,o7,t5,t6,t3,o0,y6,hg,ie,high.eq,wax0,wax1,wax2,j1,q0,q5,g7]
   ·obtain ⟨q6,q4,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with q1|⟨q1,j4,f0,j9,g1,y4⟩
    ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9,g0⟩|⟨q0,q5,j3,q9,g0⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q8|q8
       ·linarith only[o5,t0,o2,o9,t4,t3,o0,av,lm,high.eq,j0,wax0,wax1,wax2,j1,q1,j5,q8]
       ·rcases h.uCases with j2|⟨j2,f3,g2,g4,y5⟩
        ·rcases splitGap53 h.modT (by decide) (10) with j6|j6
         ·rcases step53 p (18) with f2|f2
          ·rcases step53 a (1) with f4|f4
           ·exfalso;linarith only[o1,o7,un,high.eq,j0,wax0,j5,q8,j6,f2,f4]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f7|f7
            ·exfalso;linarith only[ay,f4,f7]
            ·rcases step53 k (26) with g8|g8
             ·exfalso;linarith only[o3,un,ie,lm,high.eq,high.w5,j0,wax0,j5,j6,f2,g8]
             ·linarith only[o5,t0,o1,o7,t4,t3,high.eq,j0,wax0,wax1,wax2,j1,q1,j5,j2,j6,f2,g8]
          ·rcases step53 k (26) with f4|f4
           ·linarith only[o5,t0,o3,t4,t3,ie,high.eq,high.w5,j0,wax0,wax1,wax2,j1,j5,q8,j2,j6,f4]
           ·linarith only[o5,t0,o1,o7,t4,t3,high.eq,j0,wax0,wax1,wax2,j1,q1,j5,q8,j2,j6,f4]
         ·rcases step53 k (26) with f2|f2
          ·linarith only[o5,t0,o3,t4,t3,o0,ie,high.eq,high.w5,j0,wax0,wax1,wax2,j1,j5,q8,j2,f2]
          ·rcases step53 T (46) with f4|f4
           ·rcases splitGap53 h.modT (by decide) (11) with f7|f7
            ·linarith only[o5,t0,o1,o7,t4,t3,high.eq,j0,wax0,wax1,wax2,j1,q1,j5,q8,j2,f2,f7]
            ·exfalso;linarith only[un,f4,f7]
           ·rcases splitGap53 h.modT (by decide) (11) with f7|f7
            ·exfalso;linarith only[j2,f4,f7]
            ·linarith only[o5,t0,o1,o7,t4,t3,y9,high.eq,j0,wax0,wax1,wax2,j1,q1,q8,j2,f2,f7]
        ·rcases splitGap53 h.q.hp (by decide) (11) with j6|j6
         ·linarith only[o5,t0,t4,t3,o0,y9,um,lm,high.eq,j0,wax0,wax1,wax2,j1,q1,j5,g2,j6]
         ·linarith only[o5,t0,o1,o7,t4,t3,y9,um,high.eq,high.w5,j0,wax0,wax1,wax2,j1,q1,j5,j6]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
      ·rcases step53 p (53) with q8|q8
       ·exfalso;linarith only[o2,o3,o4,high.eq,j0,wax0,q5,q9,q2,q8]
       ·linarith only[o5,t0,o2,o9,t4,t3,ut,hg,lm,high.eq,wax0,wax1,wax2,j1,q1,q0,q2,q8]
      ·linarith only[o5,t0,o1,o7,t4,t3,ut,high.eq,j0,wax0,wax1,wax2,j1,q1,q0,q5,q9,q2]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
      ·exfalso;linarith only[o2,o9,hg,lm,q1,q5,q2]
      ·rcases h.highCash64 high with ⟨q8,j7⟩|q8|⟨q8,j7,f6,f8⟩|⟨q8,j7,f6,f8⟩
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[o7,high.eq,j0,q1,q5,j3,q2,q8]
       ·linarith only[o5,t0,o7,t4,t3,ut,high.eq,j0,wax0,wax1,wax2,j1,q1,q0,q5,j7,f6,f8]
       ·linarith only[o5,t0,o7,t4,t3,ut,lm,high.eq,j0,wax0,wax1,wax2,j1,q1,q0,q5,q2,f8]
     ·linarith only[o5,t0,o1,t4,t3,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,j1,q1,q0,q5,q9]
     ·linarith only[o5,t0,o1,t4,t3,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,j1,q1,q0,q5,q9]
    ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9,g0⟩|⟨q0,q5,j3,q9,g0⟩
     ·exfalso;linarith only[g1,q0]
     ·linarith only[o5,t0,o7,t4,t3,y6,ie,high.eq,high.w2,j0,wax0,wax1,wax2,j1,q1,j4,y4,q9]
     ·exfalso;linarith only[o2,o7,high.w2,q1,j4,j3]
     ·exfalso;linarith only[ie,high.w2,q1,j4,q5]
     ·exfalso;linarith only[ie,high.w2,q1,j4,q5]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q6,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith only[o5,o6,t0,o7,t4,t3,y9,ut,uv,av,ie,lm,high.eq,high.w2,j0,wax0,y7,q4]
    ·rcases h.mains60 high with ⟨q6,q4⟩|⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1,g3⟩|⟨q6,q4,j1,f1,g3⟩
     ·rcases h.cash67 with q1|⟨q1,j4⟩
      ·exfalso;linarith only[q6,q1]
      ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[o5,o6,t0,o7,t4,t3,y9,uv,av,ie,lm,high.eq,high.w2,j0,wax1,ge8,j4,q5]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,t0,o7,o3,t4,t3,ut,lm,high.eq,high.w2,j0,wax1,ge8,q6,q4,f1,j4]
     ·rcases h.vCases with q1|⟨q1,j4,f0,j9,g1,y4⟩
      ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[o5,o6,t0,o7,o9,t4,t3,ut,lm,high.eq,j0,wax1,ge8,q6,q4,f1,q1,q5]
      ·exfalso;linarith only[o2,o7,high.w2,j1,q1,j4]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,t0,o1,o7,t4,t3,ut,ie,lm,high.eq,j0,wax1,ge8,q6,q4,f1,j4]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,t0,o1,o7,t4,t3,ut,ie,lm,high.eq,j0,wax1,ge8,q6,q4,f1,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[o6,t0,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,high.eq,high.w2,j0,f5,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[o6,t0,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,high.eq,high.w2,j0,f5,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[o6,t0,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,high.eq,high.w2,j0,f5,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost701x93q0:MixRules62 .psi 32 ⟨1847026953,1829193211,-1718543233,459090392,960652764,-1419727156,-320717301,0,62477561,1706377263,25829523,37135220,-525967605,100,53778841,0,0⟩ 51809707:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have o8:=h.q.hr;have o9:=h.q.ha;have t2:=h.limit;have t3:=h.cz;have t4:=h.bi;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q7,f9,g9⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·rcases compatibleZero67x0 (mix) q3 (by decide) with ⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1,g3⟩
   ·linarith only[o5,o7,o3,h.q.hs,t4,t3,o0,y6,un,ezr,erz,q3,q7,f1]
   ·linarith only[o5,o7,o3,h.q.hs,t4,o0,y6,un,ezr,erz,q3,q7,f1,g3]
  ·rcases compatibleZero67x1 (mix) q3 (by decide) with ⟨q6,q4⟩|⟨q6,q4,j1⟩
   ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·linarith only[o5,o6,o1,o3,o8,o9,t4,t3,o0,ezr,erz,q3,q4,q1,j5]
     ·linarith only[o5,o6,o3,o4,t6,t3,t2,o0,ut,ez,q3,q4,q1,q0,q5]
     ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,q9]
     ·linarith only[o5,o6,o3,t4,t3,t2,y6,un,ez,ezr,erz,q3,q4,q1,q9]
     ·linarith only[o5,o6,o3,o8,t4,t3,ut,ezr,erz,q3,q4,q1,q0,j3,q9]
     ·rcases h.zero66 with q2|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·rcases h.vCases with q8|⟨q8,j7,f6,f8,y0,y3⟩
       ·rcases h.zero67 with j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q5,j2]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,j2]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,f3]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,ut,erz,q3,q4,q1,q0,q9,j2]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,j2]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,j2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        exfalso;linarith only[o1,o4,q3,q1,j3,q8,vr,vw]
      ·linarith only[o5,o6,o4,t4,t3,ut,ez,erz,q3,q4,q1,q0,j3,q9,q2]
     ·rcases h.zero66 with q2|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·rcases h.vCases with q8|⟨q8,j7,f6,f8,y0,y3⟩
       ·rcases h.zero67 with j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q5,j2]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,j2]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,f3]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,ut,erz,q3,q4,q1,q0,q9,j2]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,j2]
        ·linarith only[o5,o6,o1,o3,o8,t4,t3,t2,ut,erz,q3,q4,q1,q0,j2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        exfalso;linarith only[o1,o4,q3,q1,j3,q8,vr,vw]
      ·linarith only[o5,o6,o4,t4,t3,ut,ez,erz,q3,q4,q1,q0,j3,q9,q2]
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o5,o6,o1,o7,o3,o8,o9,t4,t3,y9,ezr,erz,q3,q4,q5]
    ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·linarith only[o5,o6,o1,o7,o3,o9,t4,t3,av,ezr,erz,q3,q4,q1,j5]
     ·linarith only[o5,o6,o2,o7,t4,t3,t2,y6,un,ez,ezr,q3,q4,q1,q5]
     ·linarith only[o5,o6,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q4,q0,q9]
     ·rcases h.zero66 with q2|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,j7⟩|q8|q8|q8
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[q5,q8]
       ·linarith only[o5,o6,o1,o7,o8,t4,t3,t2,ut,erz,hz.hw,q3,q4,q0,q8]
       ·linarith only[o5,o6,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q4,q0,j7]
       ·linarith only[o5,o6,o7,o3,o8,t4,t3,ut,erz,q3,q4,q0,q9,q2,q8]
       ·linarith only[o5,o6,o7,o8,t4,t3,t2,ut,erz,hz.hw,q3,q4,q0,q2,q8]
       ·linarith only[o5,o6,o7,o8,t4,t3,t2,ut,erz,hz.hw,q3,q4,q0,q2,q8]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,j7⟩|q8|q8|q8
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[q5,q8]
       ·linarith only[o5,o6,o1,o7,o3,o8,t4,t3,ut,erz,q3,q4,q0,q2,q8]
       ·linarith only[o5,o6,o1,o3,o8,t4,t3,ut,ue,erz,q3,q4,q0,q2,j7]
       ·linarith only[o5,o6,o7,o3,o8,o9,t4,t3,ut,erz,q3,q4,q0,q9,q8]
       ·linarith only[o5,o6,o1,o3,o8,t4,t3,ut,ue,erz,q3,q4,q0,q2,q8]
       ·linarith only[o5,o6,o1,o7,o3,o8,t4,t3,ut,erz,q3,q4,q0,q2,q8]
     ·linarith only[o5,o6,o3,o9,t4,t3,re,ut,ue,erz,q3,q4,q0,j3,q9]
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[o5,o6,o1,o7,o3,o8,t4,t3,t2,ut,erz,q3,q4,q0,q2]
      ·linarith only[o5,o6,o3,t4,t3,t2,y6,un,ue,ezr,erz,hz.hw,q3,q4,j5]
      ·linarith only[o5,o6,o7,o3,t4,t3,y6,un,ezr,erz,hz.hw,q3,q4,q9,q2]
      ·linarith only[o5,o6,o7,o3,t4,t3,t2,y6,un,ezr,erz,hz.hw,q3,q4,q2]
      ·linarith only[o5,o6,o7,o3,t4,t3,t2,y6,un,ezr,erz,hz.hw,q3,q4,q2]
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[o5,o6,o1,o7,o3,t4,t3,t2,ut,ezr,erz,q3,q4,q0,q2]
      ·linarith only[o5,o6,o3,t4,t3,t2,y6,un,ue,ezr,erz,hz.hw,q3,q4,j5]
      ·linarith only[o5,o6,o7,o3,t4,t3,y6,un,ezr,erz,hz.hw,q3,q4,q9,q2]
      ·linarith only[o5,o6,o7,o3,t4,t3,t2,y6,un,ezr,erz,hz.hw,q3,q4,q2]
      ·linarith only[o5,o6,o7,o3,t4,t3,t2,y6,un,ezr,erz,hz.hw,q3,q4,q2]
   ·linarith only[o5,o6,o1,o3,o9,t4,o0,y6,y9,un,ezr,erz,q3,q4,j1]
  ·obtain ⟨q6,q4⟩:=compatibleZero67x2 (mix) q3 (by decide)
   rcases h.fix with q1|⟨q1,j4,f0⟩
   ·rcases h.noGPay with q0|⟨q0,q5⟩|q0
    ·linarith only[o5,o6,o1,o3,o4,t4,t3,o0,ut,erz,az,q3,q4,q1,q0]
    ·exfalso;linarith only[q1,q0]
    ·linarith only[o5,o6,o3,o4,o8,o9,t4,t3,re,ut,erz,q3,q4,q1,q0]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[o5,o6,o1,o3,o8,o9,t4,t3,y9,ur,ezr,erz,q3,q4,q5]
  ·rcases h.fix with q6|⟨q6,q4,j1⟩
   ·obtain ⟨q1,j4⟩:=compatibleZero67x3 (mix) q3 (by decide)
    linarith only[o5,o6,o3,o4,o8,t4,t3,ut,rb,ezr,erz,q3,q6,j4]
   ·rcases h.cash67 with q1|⟨q1,j4⟩
    ·exfalso;linarith only[q6,q1]
    ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q3 (by decide)
     linarith only[o5,o6,o1,o3,o8,o9,t4,t3,y9,ur,ezr,erz,q3,j4,q5]
  ·rcases compatibleZero67x4 (mix) q3 (by decide) with ⟨q6,q4,j1⟩|⟨q6,q4,j1⟩|⟨q6,q4⟩
   ·linarith only[o5,o6,o2,o7,t4,t3,o0,ut,uk,ez,kz,kwz,q3,j1]
   ·linarith only[o5,o6,o2,o7,t4,o0,ut,uk,ez,kz,kwz,q3,q4,j1]
   ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
    ·exfalso;linarith only[o3,ez,kwz,q6,q1]
    ·rcases h.vCases with q0|⟨q0,q5,j3,q9,g0,g7⟩
     ·rcases h.uCases with q2|⟨q2,j5,j8,g5,g6⟩
      ·rcases splitMultiple53 hb0 (by decide) (-3) with q8|q8
       ·linarith only[o5,o6,o2,o7,h.q.hK,t4,t3,o0,y6,kwz,q4,q0,q2,q8]
       ·rcases h.zeros60 with ⟨j2,f3⟩|⟨j2,f3⟩|⟨j2,f3,g2,g4⟩|⟨j2,f3,g2,g4⟩|⟨j2,f3,g2,g4⟩|⟨j2,f3,g2,g4⟩|⟨j2,f3,g2,g4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j6|j6
         ·exfalso;linarith only[q2,j2,j6]
         ·linarith only[o5,o6,o2,o7,t5,t6,t3,o0,q4,q1,q0,q2,q8,j6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j6|j6
         ·linarith only[o5,o6,o7,t5,t6,t3,o0,y6,ay,q4,q1,q0,q2,q8,f3,j6]
         ·rcases step53 w (0) with f2|f2
          ·linarith only[o5,o6,o7,t4,t3,o0,y6,kwz,q4,q1,q0,q2,q8,f2]
          ·linarith only[o5,o6,o2,o3,t5,t6,t3,o0,y6,ez,q6,q4,q2,f2]
        ·linarith only[o5,o6,o2,o7,t5,t6,t3,o0,y6,q6,q4,q0,q2,f3,g2]
        ·linarith only[o5,o6,o2,o7,t5,t6,t3,y6,q6,q4,q0,q2,f3,g2,g4]
        ·linarith only[o5,o6,o2,o7,t5,t6,t3,o0,y6,q6,q4,q0,q2,f3,g2]
        ·linarith only[o5,o6,o2,o7,t5,t6,t3,y6,q6,q4,q0,q2,f3,g2,g4]
        ·linarith only[o5,o6,o2,o7,t5,t6,t3,y6,q6,q4,q0,q2,f3,g2,g4]
      ·rcases h.fix with q8|⟨q8,j7,f6⟩
       ·exfalso;linarith only[j5,q8]
       ·rcases h.cash67 with j2|⟨j2,f3⟩
        ·exfalso;linarith only[j5,j2]
        ·linarith only[o5,o6,o2,o7,t4,t3,o0,uk,q6,q4,q1,q0,q2,j8,f3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o5,o6,o7,t4,t3,o0,y6,kz,q6,q4,q1,q0,g7,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o6:=h.q.hL;have o7:=h.q.hi;have o9:=h.q.ha;have t3:=h.cz;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f9⟩|⟨q3,q7,f9⟩|⟨q3,q7⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q6,q4⟩|⟨q6,q4,j1⟩
   ·rcases hf with q1|q1
    ·linarith only[o6,o7,o4,t5,t6,t3,o0,y6,uv,uk,cm,hg,ie,q4,q1]
    ·linarith only[o6,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,cm,hg,q3,q4,q1]
   ·rcases hf with q1|q1
    ·linarith only[o6,o1,o7,t5,t6,t3,o0,ut,uv,cm,hg,ie,q3,j1,q1]
    ·linarith only[o6,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,cm,hg,q3,j1,q1]
  ·rcases h.far1 hg more q3 with q6|q6
   ·obtain ⟨q1,j4,f0⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
    rcases hf with q0|q0
    ·linarith only[o6,o1,o7,t5,t6,t3,o0,ut,uv,cm,hg,ie,q3,f0,q0]
    ·linarith only[o6,o1,o7,o3,t5,t6,t3,o0,y6,un,av,cm,hg,q3,f0,q0]
   ·rcases hf with q1|q1
    ·rcases h.bucket hg with q0|⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q6,q0]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,t5,t6,t3,o0,ut,uv,ie,q3,q6,q1,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,t5,t6,t3,o0,ut,uv,ie,q3,q1,q0,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,t5,t6,t3,o0,ut,uv,ie,q3,q1,q0,q5,j8]
    ·rcases h.bucket hg with q0|⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5⟩
     ·exfalso;linarith only[q6,q0]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,q3,q6,q1,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,q3,q1,q0,q5,j8]
     ·obtain ⟨q2,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[o6,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,q3,q1,q0,q5,j8]
  ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q6,q4,j1⟩|⟨q6,q4⟩
   ·linarith only[o1,o7,t5,t3,o0,ut,uv,cm,hg,ie,ef,gr,q3,q4,j1]
   ·linarith only[o6,o7,o4,h.bi,t3,y6,y9,uv,av,cm,ie,gr,her,hw,q6,q4]
  ·obtain ⟨q6,q4⟩:=compatibleFar67x3 (costs53 mix hp) q3 (by decide)
   linarith only[o6,o7,o4,h.bi,t3,y6,y9,uv,av,cm,ie,gr,her,hw,q3,q4]
  ·obtain ⟨q6,q4⟩:=compatibleFar67x4 (costs53 mix hp) q3 (by decide)
   linarith only[o6,o7,o4,h.bi,t3,y6,y9,uv,av,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have o0:=h.pay.pos;have o1:=h.q.he.1;have o3:=h.q.hv.1;have o5:=h.q.hc;have o7:=h.q.hi;have o9:=h.q.ha;have t3:=h.cz;have t4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn2 j0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,hL,q6,q0,q5]
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,hL,wax0,q1,q5]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,hL,q6,q0,q5]
     ·obtain ⟨q0,q5⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,hL,q6,q0,q5]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,wax1,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,wax0,wax1,q1,q9]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,wax1,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,h.b0,h.so,t3,o0,ut,uv,hg,ie,hk,wax1,q6,q0,q9]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,wax1,q6,q0,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,wax1,q6,q0,q9]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,o3,o9,t4,t3,o0,y6,av,hg,hk,hs,wax0,wax1,q1,q9]
     ·obtain ⟨q0,q5,j3,q9⟩:=eqn2
      linarith only[o5,o1,o7,t4,t3,o0,ut,uv,hg,ie,hk,hs,wax1,q6,q0,q9]
   ·rcases nu2 with q6|q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,h.q.hs,t4,t3,o0,y6,un,av,hk,hs,rv,lmu2,j0,q6,j3]
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,h.q.hs,t4,t3,o0,y6,un,av,hk,hs,rv,lmu2,j0,q6,j3]
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,h.q.hs,t4,t3,o0,y6,un,av,hk,hs,rv,lmu,j0,q1,j3]
     ·obtain ⟨q0,q5,j3⟩:=eqn2
      linarith only[o5,o1,o7,h.q.hs,h.b0,h.so,t3,o0,y6,ur,hk,rv,j0,wax0,j3]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q6|q6
   ·linarith only[o1,o7,o3,o9,t4,t3,o0,y6,av,cm,hk,hs,hL,lmu2,j0,y2,q6]
   ·linarith only[o7,t4,t3,o0,ut,uk,ur,cm,ie,hk,hs,rv,lmu2,j0,y2,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have y9:=h.pay.floor;have o0:=h.pay.pos;have o1:=h.q.he.1;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have o9:=h.q.ha;have t3:=h.cz;have t4:=h.bi;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5⟩
  ·have extra:=mainY j0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o3,o4,o9,t5,t6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o3,o4,o9,t5,t6,hg,hw,high.eq,wax0]
   ·obtain ⟨q6,q4,j1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[o5,o3,o9,t5,t6,t3,o0,y6,av,hg,ie,hw,high.eq,wax0,wax1,j1]
   ·obtain ⟨q6,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
    ·rcases step53 r (28) with q0|q0
     ·exfalso;linarith only[o3,o4,o9,t5,t6,hg,high.eq,wax0,q0]
     ·rcases h.uCases with q2|⟨q2,j5,j8,g5,g6⟩
      ·linarith only[o5,o6,o7,t5,t3,o0,y6,yn,ya,hg,la,high.eq,wax0,q4,q1,q0,q2]
      ·exfalso;linarith only[o2,o3,o4,t5,t6,hg,high.eq,wax0,q1,j8]
    ·rcases h.uCases with q0|⟨q0,q5,j3,q9,g0⟩
     ·linarith only[o5,o6,o1,o7,t5,t6,t3,o0,y6,ie,j0,wax0,q4,q1,q0]
     ·linarith only[o5,o6,o1,o7,o3,t5,t6,t3,o0,um,hg,high.eq,wax0,q4,q5,j3]
   ·obtain ⟨q6,q4,j1,f1⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[o5,o1,o7,o3,t5,t6,t3,o0,y6,un,av,hg,high.eq,wax0,wax1,f1]
   ·obtain ⟨q6,q4,j1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exfalso;linarith only[o2,o3,o4,o9,t5,t6,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[o3,o9,t5,t6,hg,ie,high.eq,wax0,q1,q0]
    ·rcases h.uCases with q0|⟨q0,q5,j3,q9,g0⟩
     ·rcases h.vCases with q2|⟨q2,j5,j8,g5,g6,y1⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
       ·linarith only[o5,o6,o7,t5,t3,o0,y6,hg,la,high.eq,wax0,j1,q1,q0,q2,q8]
       ·linarith only[o5,o6,o1,o7,t5,t6,t3,o0,y6,j0,wax0,j1,q0,q2,q8]
      ·linarith only[o5,o6,o7,t5,t6,t3,o0,y6,hg,ie,high.eq,wax0,j1,q0,q2,j5]
     ·linarith only[o5,o6,o1,o7,o3,t5,t6,t3,o0,um,hg,high.eq,wax0,j1,q5,j3]
   ·obtain ⟨q6,q4,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with q1|⟨q1,j4,f0,j9,g1,y4⟩
    ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9,g0⟩|⟨q0,q5,j3,q9,g0⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q0,q2]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q8|q8
       ·linarith only[o5,o2,o3,o9,t4,t3,o0,av,hg,high.eq,high.w2,wax0,wax1,j1,j5,q8]
       ·rcases h.uCases with j2|⟨j2,f3,g2,g4,y5⟩
        ·rcases splitGap53 h.modT (by decide) (10) with j6|j6
         ·rcases step53 p (18) with f2|f2
          ·rcases step53 a (1) with f4|f4
           ·exfalso;linarith only[o1,o7,un,high.eq,j0,wax0,j5,q8,j6,f2,f4]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f7|f7
            ·exfalso;linarith only[ay,f4,f7]
            ·rcases step53 k (26) with g8|g8
             ·exfalso;linarith only[o3,un,ie,lm,high.eq,high.w5,j0,wax0,j5,j6,f2,g8]
             ·linarith only[o5,o1,o7,t4,t3,high.eq,j0,wax0,wax1,j1,q1,j5,j2,j6,f2,g8]
          ·rcases step53 k (26) with f4|f4
           ·linarith only[o5,o3,t4,t3,ie,high.eq,high.w5,j0,wax0,wax1,j1,j5,q8,j2,j6,f4]
           ·linarith only[o5,o1,o7,t4,t3,high.eq,j0,wax0,wax1,j1,q1,j5,q8,j2,j6,f4]
         ·rcases step53 k (26) with f2|f2
          ·linarith only[o5,o3,t4,t3,o0,ie,high.eq,high.w5,j0,wax0,wax1,j1,j5,q8,j2,f2]
          ·rcases step53 T (46) with f4|f4
           ·rcases splitGap53 h.modT (by decide) (11) with f7|f7
            ·linarith only[o5,o1,o7,t4,t3,high.eq,j0,wax0,wax1,j1,q1,j5,q8,j2,f2,f7]
            ·exfalso;linarith only[un,f4,f7]
           ·rcases splitGap53 h.modT (by decide) (11) with f7|f7
            ·exfalso;linarith only[j2,f4,f7]
            ·linarith only[o5,o1,o7,t4,t3,y9,high.eq,j0,wax0,wax1,j1,q1,q8,j2,f2,f7]
        ·rcases splitGap53 h.q.hp (by decide) (11) with j6|j6
         ·linarith only[o5,t4,t3,o0,y9,um,lm,high.eq,j0,wax0,wax1,j1,q1,j5,g2,j6]
         ·linarith only[o5,o1,o7,t4,t3,y9,um,high.eq,high.w5,j0,wax0,wax1,j1,q1,j5,j6]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
      ·linarith only[o5,o2,o3,o9,t4,t3,ut,high.eq,high.w2,j0,wax0,wax1,j1,q0,q9,q2]
      ·rcases step53 p (79) with q8|q8
       ·linarith only[o5,t4,t3,ut,ie,high.eq,j0,wax0,wax1,j1,q1,q0,q5,q9,q2,q8]
       ·linarith only[o5,o1,o7,t4,t3,ut,high.eq,j0,wax0,wax1,j1,q1,q0,q5,q2,q8]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
      ·exfalso;linarith only[o2,o9,hg,lm,q1,q5,q2]
      ·rcases h.highCash64 high with ⟨q8,j7⟩|q8|⟨q8,j7,f6,f8⟩|⟨q8,j7,f6,f8⟩
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[o7,high.eq,j0,q1,q5,j3,q2,q8]
       ·linarith only[o5,o7,t4,t3,ut,high.eq,j0,wax0,wax1,j1,q1,q0,q5,j7,f6,f8]
       ·linarith only[o5,o7,t4,t3,ut,lm,high.eq,j0,wax0,wax1,j1,q1,q0,q5,q2,f8]
     ·linarith only[o5,o1,t4,t3,ut,ie,lm,high.eq,j0,wax0,wax1,j1,q1,q0,q5,q9]
     ·linarith only[o5,o1,t4,t3,ut,ie,lm,high.eq,j0,wax0,wax1,j1,q1,q0,q5,q9]
    ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9⟩|⟨q0,q5,j3,q9,g0⟩|⟨q0,q5,j3,q9,g0⟩
     ·exfalso;linarith only[g1,q0]
     ·linarith only[o5,o7,t4,t3,y6,ie,high.eq,high.w2,j0,wax0,wax1,j1,q1,j4,y4,q9]
     ·exfalso;linarith only[o2,o7,high.w2,q1,j4,j3]
     ·exfalso;linarith only[ie,high.w2,q1,j4,q5]
     ·exfalso;linarith only[ie,high.w2,q1,j4,q5]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q6,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9,g1⟩|⟨q1,j4,f0,j9,g1⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exfalso;linarith only[q1,q0]
      ·linarith only[o5,o6,o7,t4,t3,y9,uv,av,ie,lm,high.eq,high.w2,j0,wax0,q4,q5]
     ·linarith only[o5,o6,o1,o7,o3,t4,t3,ut,high.eq,high.w2,j0,wax0,q4,q1,j4,j9]
     ·linarith only[o5,o6,o7,t4,t3,ut,uv,ie,high.eq,high.w2,high.w5,j0,wax0,q4,q1,j9]
     ·linarith only[o5,o6,o1,o7,t4,t3,ut,ie,lm,high.eq,j0,wax0,q4,q1,j4,j9]
     ·linarith only[o5,o6,o1,o7,t4,t3,ut,ie,lm,high.eq,j0,wax0,q4,q1,j4,j9]
    ·rcases h.mains60 high with ⟨q6,q4⟩|⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1⟩|⟨q6,q4,j1,f1,g3⟩|⟨q6,q4,j1,f1,g3⟩
     ·rcases h.cash67 with q1|⟨q1,j4⟩
      ·exfalso;linarith only[q6,q1]
      ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[o5,o6,o7,t4,t3,y9,uv,av,ie,lm,high.eq,high.w2,j0,ge8,j4,q5]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,o1,o7,o3,t4,t3,ut,high.eq,high.w2,j0,ge8,q6,q4,f1,j4]
     ·rcases h.vCases with q1|⟨q1,j4,f0,j9,g1,y4⟩
      ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[o5,o6,o7,o9,t4,t3,ut,lm,high.eq,j0,ge8,q6,q4,f1,q1,q5]
      ·exfalso;linarith only[o2,o7,high.w2,j1,q1,j4]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,o1,o7,t4,t3,ut,ie,lm,high.eq,j0,ge8,q6,q4,f1,j4]
     ·obtain ⟨q1,j4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[o5,o6,o1,o7,t4,t3,ut,ie,lm,high.eq,j0,ge8,q6,q4,f1,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q6|⟨q6,q4⟩|q6
   ·linarith only[o6,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,high.eq,j0,f5,y2,q6]
   ·linarith only[o1,o7,o3,t5,t6,t3,o0,y6,un,av,high.eq,j0,f5,y2,q6,q4]
   ·rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9⟩|⟨q1,j4,f0,j9,g1⟩|⟨q1,j4,f0,j9,g1⟩
    ·rcases h.vCases with q0|⟨q0,q5,j3,q9,g0,g7⟩
     ·rcases h.cash67 with q2|⟨q2,j5⟩
      ·exfalso;linarith only[q1,q2]
      ·linarith only[o6,o1,o7,t4,t3,o0,av,lm,high.eq,high.w2,j0,f5,y2,q6,q0,j5]
     ·exfalso;linarith only[q1,g0]
    ·linarith only[o6,o1,o7,o3,t4,t3,ut,high.eq,high.w2,j0,f5,y2,q6,q1,j4,j9]
    ·linarith only[o6,o7,t4,t3,o0,ut,lm,high.eq,high.w2,j0,f5,y2,q6,q1,j4,j9]
    ·linarith only[o6,o1,o7,t4,t3,ut,ie,lm,high.eq,j0,f5,y2,q6,q1,j4,j9]
    ·linarith only[o6,o1,o7,t4,t3,ut,ie,lm,high.eq,j0,f5,y2,q6,q1,j4,j9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q6|⟨q6,q4,j1⟩|q6
   ·linarith only[o6,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,high.eq,j0,f5,y2,q6]
   ·linarith only[o1,o7,t5,t6,t3,o0,y6,un,av,lm,high.w2,j0,f5,y2,q6,q4]
   ·linarith only[o6,o7,t4,t3,y9,ut,uv,av,ie,lm,high.eq,high.w2,j0,f5,y2,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[o6,o1,o7,o3,o9,t5,t6,t3,o0,y6,av,cm,high.eq,high.w2,f5,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
