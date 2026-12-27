import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofF3263x65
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
theorem pay71PriceProofF3263x65:Rules53 .f 32 ⟨30000003000,11470642262,-29999997000,6027327800,17499697316,-23527009116,-1177513021,0,4648632291,18453950441,838006664,1428356525,-12913372829,100,1126850430,171719119,263027325⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y8:=h.pay.pos;have y9:=h.q.he.1;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o6:=h.q.hr;have o8:=h.q.hX;have t1:=h.limit;have t2:=h.cz;have t3:=h.bi;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o3,o1,h.q.hs,t3,t2,y8,y4,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,j1⟩|q3
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[o3,o4,o8,o1,t3,t2,y8,un,ez,ezr,erz,az,hz.hw,t0,y0,q9]
    ·linarith only[o3,o4,o8,y9,o1,t5,t2,t1,y8,ut,ez,t0,y0,q3,q1,q4]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[o3,o4,o8,o1,o6,t3,t2,y4,un,ezr,hz.hw,t0,y0,j0,q5,q2]
     ·rcases step53 a (10) with q0|q0
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,t3,t2,t1,y8,ut,ez,erz,y0,q1,q2,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q9]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o6,t3,t2,y4,re,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,t1,ut,ez,ezr,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,t1,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,t1,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q2,q9,q0]
      ·linarith only[o3,o4,o8,y9,t3,t2,t1,ut,ez,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o6,t3,t2,y4,re,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,t3,t2,t1,ut,ez,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,ut,ez,erz,t0,y0,q1,j0,q5]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o6,t3,t2,t1,ut,ez,erz,t0,y0,q1,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,y4,ut,ezr,erz,t0,y0,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ez,ezr,t0,y0,q2,q9,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o2,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o6,t3,t2,y4,re,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,y4,un,ezr,t0,y0,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o6,t3,t2,ut,ez,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o6,t3,t2,t1,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,o1,o2,t3,t2,t1,y4,ut,ezr,erz,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q9,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o2,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[o3,o4,o8,o1,t3,t2,y8,un,ez,ezr,erz,az,hz.hw,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[o3,o4,o8,o1,o2,t3,t2,un,ez,ezr,az,hz.hw,t0,y0,q3,q9]
    ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,ez,t0,y0,q3,q1,q4]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[o3,o4,o8,o1,o6,t3,t2,y4,un,ezr,hz.hw,t0,y0,j0,q5,q2]
     ·rcases step53 a (10) with q0|q0
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,t3,t2,t1,y8,ut,ez,erz,hz.hw,y0,q1,q2,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q9]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·rcases h.neg hz with q2|⟨q2,q9⟩
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j3⟩|q7|q7|q7
       ·exfalso;linarith only[q1,q7]
       ·exfalso;linarith only[q4,q7]
       ·linarith only[o3,o4,o8,o6,t3,t2,y4,re,un,ez,ezr,t0,y0,q5,q0,q7]
       ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q5,q7]
       ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,y4,un,ezr,t0,y0,q7,j3]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q7]
       ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,y4,ut,ezr,erz,t0,y0,q7]
       ·linarith only[o3,o4,o8,y9,o6,t3,t2,t1,ut,ez,ezr,hz.hw,t0,y0,q1,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j3⟩|q7|q7|q7
       ·exfalso;linarith only[q1,q7]
       ·exfalso;linarith only[q4,q7]
       ·linarith only[o3,o4,o8,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q0,q8,q7]
       ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q5,q7]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,j3]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q7]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q7]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q7]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j3⟩|q7|q7|q7
       ·exfalso;linarith only[q1,q7]
       ·exfalso;linarith only[q4,q7]
       ·linarith only[o3,o4,o8,o6,t3,t2,y4,re,un,ez,ezr,t0,y0,q5,q0,q7]
       ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q5,q7]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,j3]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q7]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q7]
       ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q7]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,y4,un,ezr,t0,y0,q3,q5,q2]
    ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,ut,ez,erz,t0,y0,q1,j0,q5]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o6,t3,t2,t1,ut,ez,erz,t0,y0,q1,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,y4,ut,ezr,erz,t0,y0,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ez,ezr,t0,y0,q2,q9,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o2,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o6,t3,t2,y4,re,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,y4,un,ezr,t0,y0,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o6,t3,t2,ut,ez,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o6,t3,t2,t1,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,o1,o2,t3,t2,t1,y4,ut,ezr,erz,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q9,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,o2,o6,t3,t2,y4,un,ez,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,t3,t2,t1,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with q3|⟨q3,j1,j7,j4,f4,f5⟩
   ·rcases h.fix with q1|⟨q1,q4,j0⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
     ·exfalso;linarith only[o1,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
      ·linarith only[o3,o4,o8,o0,t3,t5,t2,y8,ut,ez,kwz,y0,q3,q1,q0]
      ·rcases h.zeros60 with ⟨q7,j3⟩|⟨q7,j3⟩|⟨q7,j3,j8,f1⟩|⟨q7,j3,j8,f1⟩|⟨q7,j3,j8,f1⟩|⟨q7,j3,j8,f1⟩|⟨q7,j3,j8,f1⟩
       ·exfalso;linarith only[q1,q7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f0|f0
        ·rcases step53 r (8) with j5|j5
         ·linarith only[o3,o4,o8,o5,t3,t5,t2,y8,ut,y0,q3,q1,q2,q0,j5]
         ·linarith only[o3,o4,o8,o0,o5,t3,t2,y8,ut,ay,y0,q3,q1,q0,j3,f0,j5]
        ·rcases step53 w (0) with j5|j5
         ·linarith only[o3,o4,o8,o5,h.q.hK,t3,t2,y8,ut,y0,q3,q1,q2,q0,j5]
         ·linarith only[o3,o4,o8,o0,o1,t3,t5,t2,y8,ut,ez,tf,y0,q1,j5]
       ·linarith only[o3,o4,o8,o0,o5,t3,t5,t2,y8,ut,tf,y0,q3,q1,j3,j8]
       ·linarith only[o3,o4,o8,o0,o5,t3,t5,t2,y8,ut,tf,y0,q3,q1,j3,j8]
       ·linarith only[o3,o4,o8,o0,o5,t3,t5,t2,y8,ut,tf,y0,q3,q1,j3,j8]
       ·linarith only[o3,o4,o8,o0,o1,t3,t5,t2,ut,ez,tf,y0,q1,j3,j8,f1]
       ·linarith only[o3,o4,o8,o0,o1,t3,t5,t2,ut,ez,tf,y0,q1,j3,j8,f1]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases h.uCases with q0|⟨q0,q8,f2,g0,g1⟩
      ·rcases splitGap53 h.q.hp (by decide) (3) with q7|q7
       ·exfalso;linarith only[o1,ez,kwz,tf,q7]
       ·rcases splitGap53 h.modT (by decide) (0) with f0|f0
        ·exfalso;linarith only[q1,q0,f0]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j5|j5
         ·linarith only[o3,o4,o8,o0,t3,t5,t2,y8,ez,kwz,y0,q3,q0,f0,j5]
         ·linarith only[o3,o4,o8,o0,o5,t3,t5,t2,y8,y0,q3,q0,q7,f0,j5]
      ·rcases splitGap53 h.q.hp (by decide) (3) with q7|q7
       ·exfalso;linarith only[o1,ez,kwz,tf,q7]
       ·rcases step53 T (15) with f0|f0
        ·rcases h.neg hz with j5|⟨j5,g9⟩
         ·rcases step53 T (10) with f3|f3
          ·rcases step53 w (0) with f6|f6
           ·linarith only[o3,o4,o8,o0,t3,t2,uk,ez,tf,y0,q3,q9,q0,f2,f3,f6]
           ·linarith only[o3,o4,o8,o0,t3,t2,y8,uk,ez,tf,y0,q3,q9,q0,f2,f6]
          ·rcases splitGap53 h.modT (by decide) (2) with f6|f6
           ·exfalso;linarith only[um,f3,f6]
           ·linarith only[o3,o4,o8,o0,t3,t2,y8,uk,ez,tf,y0,q3,q0,j5,f6]
         ·rcases splitGap53 h.modT (by decide) (3) with f3|f3
          ·rcases splitMultiple53 hb0 (by decide) (-2) with f6|f6
           ·linarith only[o3,o4,o8,o0,t3,t2,um,ez,kwz,y0,q3,q9,f2,j5,f3,f6]
           ·linarith only[o3,o4,o8,o5,t3,t2,um,kwz,y0,q3,q9,f2,q7,j5,f3,f6]
          ·exfalso;linarith only[q0,f0,f3]
        ·rcases splitGap53 h.modT (by decide) (3) with j5|j5
         ·exfalso;linarith only[um,f0,j5]
         ·rcases splitMultiple53 hb0 (by decide) (-2) with f3|f3
          ·linarith only[o3,o4,o8,o0,t3,t2,y8,um,uk,ez,kwz,y0,q3,j5,f3]
          ·linarith only[o3,o4,o8,o0,o5,t3,t2,y8,um,uk,y0,q3,q7,j5,f3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
    rcases h.neg hz with q1|⟨q1,q4⟩
    ·linarith only[o3,o4,o8,o5,t3,t2,y8,y4,tf,y0,q3,j4,f5,ve,q1]
    ·linarith only[o3,o4,o8,o5,t3,t2,y8,y4,kz,tf,y0,q3,f5,ve,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y8:=h.pay.pos;have o0:=h.q.he.2;have o2:=h.q.hv.2;have o4:=h.q.hL;have o8:=h.q.hX;have t2:=h.cz;have t3:=h.bi;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j2⟩|⟨j6,j2⟩
  ·rcases h.fix with q3|⟨q3,j1,j7⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[o4,o8,o0,h.q.ha,t3,t5,t2,y8,y4,un,av,cm,hg,ie,j2,q1,q2]
     ·linarith only[o4,o8,o0,t3,t5,t2,y8,ut,uv,cm,hg,ie,j6,j2,q3,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[o4,o8,o0,h.q.ha,t3,t5,t2,y8,y4,ut,av,cm,hg,ie,j6,j2,q2]
     ·linarith only[o4,o8,o0,t3,t5,t2,y8,ut,uv,cm,hg,ie,j6,j2,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[o4,o8,o0,o2,h.q.ha,t3,t5,t2,y8,av,cm,hg,j2,q3,j1,q2,q0]
      ·linarith only[o4,o8,o0,h.q.hv.1,o2,t3,t5,t2,y8,um,av,cm,hg,j6,j2,q4,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[o4,o8,o0,h.q.hv.1,o2,h.q.ha,t3,t5,t2,y8,av,cm,hg,j6,j2,q3,q0]
      ·linarith only[o4,o8,o0,h.q.hv.1,o2,t3,t5,t2,y8,um,av,cm,hg,j6,j2,q4,q0]
  ·rcases hf with q3|q3
   ·linarith only[o4,o8,o0,o2,t3,t5,t2,y8,um,ut,uv,cm,hg,j6,j2,q3]
   ·linarith only[o4,o8,h.q.hi,t3,t5,t2,y8,y4,un,uv,av,cm,ie,ef,her,j2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y8:=h.pay.pos;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have t2:=h.cz;have t3:=h.bi;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[o3,o0,o1,o2,h.q.ha,t3,t5,t2,y8,y4,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[o3,o0,o2,t3,t5,t2,y8,um,ut,uv,hg,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[o3,o0,o1,o2,h.q.ha,t3,t5,t2,y8,y4,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[o3,o0,o2,t3,t5,t2,y8,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[o3,o0,o1,o2,h.q.ha,t3,t5,t2,y8,y4,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
      ·rcases step53 w (10) with q0|q0
       ·linarith only[o3,o0,o2,t3,t2,y8,ut,hg,hk,wax0,wax1,wax2,wax3,q3,q1,q2,q0]
       ·linarith only[o3,o0,o1,o2,t5,t2,y8,ut,hk,q6,wax1,wax2,wax3,q1,q2,q0]
      ·linarith only[o3,h.q.hi,t3,t5,t2,y8,ut,uv,ie,hk,q6,wax1,wax2,wax3,q1,q2]
     ·rcases step53 T (2) with q2|q2
      ·rcases h.uCases with q0|⟨q0,q8,f2,g0,g1⟩
       ·rcases h.vCases with q7|⟨q7,j3,j8,f1,g4,g6⟩
        ·linarith only[o3,o0,o2,t3,t5,t2,y8,hg,hk,wax0,wax1,wax2,wax3,q3,q1,q0,q7]
        ·have vr:=hv q7
         exfalso;linarith only[q1,g4]
       ·rcases step53 w (10) with q7|q7
        ·linarith only[o3,o0,o2,t3,t2,uv,hg,hk,wax0,wax1,wax2,wax3,q3,q4,q2,q0,f2,q7]
        ·rcases step53 k (4) with f0|f0
         ·linarith only[o3,o0,o1,o2,t5,t2,y8,um,hk,q6,wax1,wax2,wax3,q1,q7,f0]
         ·rcases splitGap53 h.q.hp (by decide) (7) with j5|j5
          ·exfalso;linarith only[o0,hk,q7,f0,j5]
          ·linarith only[o3,o1,t3,t5,t2,y8,um,ie,hk,q6,wax1,wax2,wax3,q1,q7,j5]
      ·rcases step53 w (10) with q0|q0
       ·rcases h.vCases with q7|⟨q7,j3,j8,f1,g4,g6⟩
        ·linarith only[o3,o0,o2,t3,t2,y8,um,av,hg,hk,wax0,wax1,wax2,wax3,q3,q4,q0,q7]
        ·have vr:=hv q7
         exfalso;linarith only[q2,g4]
       ·rcases step53 k (4) with q7|q7
        ·linarith only[o3,o0,o1,o2,t5,t2,y8,um,hg,wax0,wax1,wax2,wax3,q3,q2,q0,q7]
        ·linarith only[o3,o0,t3,t5,t2,y8,um,uv,hk,q6,wax1,wax2,wax3,q2,q0,q7]
   ·rcases h.vCases with q3|⟨q3,j1,j7,j4,f4,f5⟩
    ·linarith only[o3,h.q.hr,t3,t5,t2,y8,y4,re,uk,ur,ie,q6,wax0,wax1,wax2,q3]
    ·have vr:=hv q3
     linarith only[o3,o0,h.q.hi,t3,t5,t2,y8,y4,hk,q6,wax0,wax1,wax2,q3,f5,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[o0,h.q.ha,t3,t5,t2,y8,y4,re,un,av,cm,ie,hk,lmu,xmu,q6,y,q3]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q6,q1]
    ·linarith only[o2,t3,t5,t2,y8,ut,uv,ue,ie,hk,rv,lmu,xmu,q6,y,q3,q4]
    ·rcases nearDiv53 nuq with q2|⟨q2,q9⟩
     ·linarith only[o0,o2,t3,t5,t2,y8,um,ut,uv,hk,lmu,xmu,y,q3,q1,q4,q2]
     ·rcases h.vCases with q0|⟨q0,q8,f2,g0,g1,g5⟩
      ·linarith only[h.q.hr,t3,t5,t2,y8,y4,re,uk,ur,ie,xmu,y,q1,q4,q2,q9,q0]
      ·have vr:=hv q0
       linarith only[o0,h.q.hi,t3,t5,t2,y8,y4,hk,xmu,y,q1,q4,q2,q9,q0,g5,vr]
    ·linarith only[o2,t3,t5,t2,y8,ut,uv,ue,cm,ie,hk,rv,lmu,xmu,y,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y6:=h.pay.floor;have y8:=h.pay.pos;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o7:=h.q.ha;have o8:=h.q.hX;have t2:=h.cz;have t3:=h.bi;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o1,o2,o7,h.b0,t5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o1,o2,o7,h.b0,t5,hg,hw,high.eq,wax0]
   ·linarith only[o3,o8,o1,o2,t5,t2,y8,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q3|q3
    ·rcases step53 k (17) with q1|q1
     ·rcases h.uCases with q2|⟨q2,q9,f9,g2,g3⟩
      ·linarith only[o3,o4,o8,o1,o2,o7,t2,y8,y4,hg,ie,la,high.eq,wax0,wax1,q1,q2]
      ·exfalso;linarith only[o0,o1,o2,h.b0,t5,hg,high.eq,wax0,q3,f9]
     ·linarith only[o3,o4,o8,o0,t3,t2,y8,y4,un,av,hg,la,high.eq,wax0,wax1,q3,q1]
    ·linarith only[o3,o4,o8,h.q.hi,t3,t5,t2,y8,ut,uv,av,ie,high.eq,q6,wax0,wax1,q3]
   ·linarith only[o3,o1,t3,t5,t2,y8,y4,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·exfalso;linarith only[o0,o1,o2,o7,h.b0,t5,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[o1,o7,h.b0,t5,hg,ie,high.eq,wax0,q3,q1]
    ·rcases h.vCases with q1|⟨q1,q4,j0,q5,f7,f8⟩
     ·rcases h.uCases with q2|⟨q2,q9,f9,g2,g3⟩
      ·linarith only[o3,o4,o0,h.q.hi,t3,t5,t2,y8,y4,q6,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[o3,o4,o0,o2,t3,t5,t2,y8,um,hg,high.eq,wax0,wax1,wax2,q1,q9,f9]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
      ·exfalso;linarith only[o0,hg,high.eq,wax0,q4,q5,q2]
      ·linarith only[o3,o4,h.q.hi,t3,t2,y4,y6,ie,high.eq,q6,wax0,wax1,wax2,q1,q4,f8,q2]
   ·rcases h.mains60 high with ⟨q3,j1⟩|⟨q3,j1,j7,j4⟩|⟨q3,j1,j7,j4⟩|⟨q3,j1,j7,j4,f4⟩|⟨q3,j1,j7,j4,f4⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[o3,o8,t3,t2,y8,y6,uv,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q4]
    ·rcases step53 p (53) with q1|q1
     ·linarith only[o3,o8,o0,o1,o2,t3,t2,ut,high.eq,q6,wax0,wax1,wax2,q3,j1,j4,q1]
     ·linarith only[o3,o8,o0,o2,o7,t3,t2,ut,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q3,q1]
    ·rcases h.vCases with q1|⟨q1,q4,j0,q5,f7,f8⟩
     ·linarith only[o3,o8,o0,t3,t2,ut,lm,high.eq,high.w5,q6,wax0,wax1,wax2,q3,j1,j4,q1]
     ·exfalso;linarith only[o0,h.q.hi,high.w2,j7,q1,q4]
    ·linarith only[o3,o8,o1,o2,t3,t2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,j1,j4]
    ·linarith only[o3,o8,o0,o1,t3,t2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,j1,j4]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o3,o4,o8,o1,o2,t3,t2,y6,ut,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o3,o4,o8,o1,o2,t3,t2,y6,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o8,o0,o2,t3,t2,y8,y4,ut,av,lm,la,high.eq,high.w2,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o8,o0,o2,t3,t2,y8,y4,ut,av,lm,la,high.eq,high.w2,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o8,o0,o2,t3,t2,y8,y4,ut,av,lm,la,high.eq,high.w2,q6,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF3263x65
section ProofsLocalPay71PriceProofF3263x59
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
theorem pay71PriceProofF3263x59:Rules53 .f 32 ⟨30000003000,14620881994,-29999997000,6074210032,17647859602,23722053634,-2077590225,0,4530664116,5000,778513569,2673062229,-12783931344,100,1130570711,185360254,256852458⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y8:=h.pay.pos;have y9:=h.q.he.1;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o6:=h.q.hr;have o8:=h.q.hX;have t1:=h.limit;have t2:=h.cz;have t3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o3,y9,o6,t3,t2,y8,y4,un,ur,ezr,erz,kz,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,j1⟩|q3
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y8,ezr,erz,az,hz.hw,t0,y0,q9]
    ·linarith only[o3,o4,o8,y9,o1,o2,h.so,t2,t1,y8,ut,t0,y0,q3,q1,q4]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,t0,y0,q1,j0,q5,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,y8,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2,q9]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,erz,t0,y0,q5,q2]
     ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q5,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2,q9]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,j0,q5]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ezr,t0,y0,q3,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,hz.hw,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q8]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ezr,t0,y0,q3,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q9,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q8]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y8,ezr,erz,az,hz.hw,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ezr,erz,az,hz.hw,t0,y0,q3,q9]
    ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,ezr,t0,y0,q3,q1,q4]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,t0,y0,q1,j0,q5,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,y8,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,y4,ut,ezr,erz,t0,y0,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,erz,t0,y0,q5,q2]
     ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q5,q2]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2,q9]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q2]
    ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,j0,q5]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ezr,hz.hw,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,y4,ut,ezr,erz,t0,y0,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,hz.hw,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q8]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o6,t3,t2,y4,un,ezr,hz.hw,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,y4,ut,ezr,erz,t0,y0,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q9,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
     ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,ut,erz,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q4,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,y4,un,ezr,t0,y0,q5,q2,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,t3,t2,t1,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q8]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,ut,erz,hz.hw,t0,y0,q1,q5,q0]
      ·linarith only[o3,o4,o8,y9,o2,o6,t3,t2,t1,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[o3,o4,o8,y9,o1,o2,o6,t3,t2,t1,ut,erz,t0,y0,q1,q0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with q3|⟨q3,j1,j7,j4,f4,f5⟩
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
     ·exfalso;linarith only[o1,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
      ·linarith only[o3,o4,o8,y9,o2,t3,h.so,t2,y8,ut,kwz,y0,q3,q1,q0]
      ·linarith only[o3,o4,o8,y9,t3,h.so,t2,y8,ut,kwz,y0,q3,q1,q2,q0]
    ·rcases h.uCases with q2|⟨q2,q9,f9,g2,g3⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
      ·exfalso;linarith only[o1,ez,kwz,tf,q0]
      ·linarith only[o3,o4,o8,y9,o2,t3,h.so,t2,y8,kwz,y0,q3,q1,q2,q0]
     ·linarith only[o3,o4,o8,y9,o2,t3,t2,y8,uk,kwz,tf,y0,q3,q4,q2,f9]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
    rcases h.neg hz with q1|⟨q1,q4⟩
    ·linarith only[o3,o4,o8,y9,h.q.hi,t3,t2,y8,y4,tf,y0,q3,j4,f5,q1]
    ·linarith only[o3,o4,o8,y9,h.q.hi,t3,t2,y8,y4,kz,tf,y0,q3,f5,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pos;have y9:=h.q.he.1;have o4:=h.q.hL;have o8:=h.q.hX;have t2:=h.cz;have t3:=h.bi;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j2⟩|⟨j6,j2⟩
  ·rcases hf with q3|q3
   ·rcases h.fix with q1|⟨q1,q4,j0⟩
    ·rcases more (by omega) with q2|q2
     ·linarith only[o4,o8,y9,h.q.hi,h.q.ha,t3,t5,t2,y8,ut,cm,hg,ie,j2,q3,q1,q2]
     ·linarith only[o4,o8,y9,h.q.hi,t3,t5,t2,y8,ut,cm,hg,ie,j6,j2,q1,q2]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases more (by omega) with q0|q0
      ·linarith only[o4,o8,y9,h.q.ha,t3,t5,t2,y8,av,cm,hg,ie,j2,q3,q1,q4,q0]
      ·linarith only[o4,o8,y9,t3,t5,t2,y8,um,cm,hg,ie,j6,j2,q1,q4,q0]
   ·rcases more (by omega) with q1|q1
    ·linarith only[o4,o8,y9,h.q.hi,h.q.hv.1,h.q.ha,t3,t5,t2,y8,h.pay.pole.1,av,cm,hg,j6,j2,q1]
    ·linarith only[o4,o8,y9,t3,t5,t2,y8,um,ut,uv,cm,hg,ie,j6,j2,q1]
  ·rcases hf with q3|q3
   ·linarith only[o4,o8,y9,t3,t5,t2,y8,um,ut,uv,cm,hg,ie,j6,j2,q3]
   ·linarith only[o4,o8,y9,h.q.hi,t3,t5,t2,y8,h.pay.pole.1,av,cm,hg,ie,gr,hw,j2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y8:=h.pay.pos;have y9:=h.q.he.1;have o1:=h.q.hv.1;have o3:=h.q.hc;have o5:=h.q.hi;have t2:=h.cz;have t3:=h.bi;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[o3,y9,o5,o1,h.q.ha,t3,t5,t2,y8,y4,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[o3,y9,t3,t5,t2,y8,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[o3,y9,o5,o1,h.q.ha,t3,t5,t2,y8,y4,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[o3,y9,t3,t5,t2,y8,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[o3,y9,o5,o1,h.q.ha,t3,t5,t2,y8,y4,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[o3,y9,t3,t5,t2,y8,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·linarith only[o3,y9,o5,t3,t5,t2,y8,y4,un,ur,ie,hk,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[y9,o1,h.q.hr,h.q.ha,t3,t5,t2,y8,y4,av,cm,ie,hs,lmu,xmu,q6,y,q3]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q6,q1]
    ·linarith only[y9,o5,h.q.hr,t3,t5,t2,y8,y4,ur,ie,hk,lmu,xmu,q6,y,q3,q4]
    ·rcases nearDiv53 nuq with q2|⟨q2,q9⟩
     ·linarith only[y9,t3,t5,t2,y8,um,ut,uv,ie,hk,lmu,xmu,y,q3,q1,q4,q2]
     ·linarith only[y9,o5,t3,t5,t2,y8,y4,un,ur,ie,hk,xmu,y,q1,q4,q2,q9]
    ·linarith only[y9,o5,h.q.hr,t3,t5,t2,y8,y4,ur,cm,ie,hk,lmu,xmu,y,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y6:=h.pay.floor;have y8:=h.pay.pos;have y9:=h.q.he.1;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o7:=h.q.ha;have o8:=h.q.hX;have t2:=h.cz;have t3:=h.bi;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o1,o2,o7,h.b0,t5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o1,o2,o7,h.b0,t5,hg,hw,high.eq,wax0]
   ·linarith only[o3,o8,o1,h.b0,t5,t2,y8,y4,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q3|q3
    ·rcases step53 r (28) with q1|q1
     ·exfalso;linarith only[o1,o2,o7,h.b0,t5,hg,high.eq,wax0,q1]
     ·linarith only[o3,o4,o8,o1,o7,t3,t2,y8,ut,av,hg,la,high.eq,wax0,wax1,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q4,j0,q5,f7⟩
     ·linarith only[o3,o4,o8,y9,o5,t3,t5,t2,y8,y4,ie,q6,wax0,wax1,q3,q1]
     ·linarith only[o3,o4,o8,y9,o5,t3,t5,t2,y8,um,uv,hg,high.eq,wax0,wax1,q4,j0]
   ·linarith only[o3,y9,o5,o1,t3,t5,t2,y8,y4,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·exfalso;linarith only[o0,o1,o2,o7,h.b0,t5,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[o1,o7,h.b0,t5,hg,ie,high.eq,wax0,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q4,j0,q5,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
      ·rcases h.vCases with q0|⟨q0,q8,f2,g0,g1,g5⟩
       ·linarith only[o3,o4,o5,t3,t2,y8,y4,la,high.eq,q6,wax0,wax1,wax2,q3,q1,q2,q0]
       ·exfalso;linarith only[o0,hg,high.eq,wax0,q2,q8,g0]
      ·rcases step53 w (42) with q0|q0
       ·linarith only[o3,o4,y9,o5,t3,t2,y8,y4,ie,q6,wax0,wax1,wax2,q1,q2,q0]
       ·linarith only[o3,o4,y9,o1,t3,t5,t2,y8,y4,ie,q6,wax0,wax1,wax2,q1,q0]
     ·rcases step53 k (21) with q2|q2
      ·rcases step53 e (0) with q0|q0
       ·exfalso;linarith only[o1,h.b0,t5,hg,ie,high.eq,wax0,j0,q2,q0]
       ·linarith only[o3,o4,t3,t5,t2,y8,um,uv,hg,high.eq,wax0,wax1,wax2,q4,j0,q2,q0]
      ·rcases h.fix with q0|⟨q0,q8,f2⟩
       ·exfalso;linarith only[q4,q0]
       ·linarith only[o3,o4,y9,o5,t3,t2,y8,um,high.eq,q6,wax0,wax1,wax2,j0,q2,q8,f2]
   ·rcases h.mains60 high with ⟨q3,j1⟩|⟨q3,j1,j7,j4⟩|⟨q3,j1,j7,j4⟩|⟨q3,j1,j7,j4,f4⟩|⟨q3,j1,j7,j4,f4⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[o3,o8,y9,o5,t3,t2,y6,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·rcases step53 p (53) with q2|q2
      ·exfalso;linarith only[o0,o1,o2,high.eq,q6,wax0,j1,j4,q1,q2]
      ·linarith only[o3,o8,o1,o7,t3,t2,ut,hg,ie,lm,high.w2,wax0,wax1,wax2,q3,q1,q2]
     ·linarith only[o3,o8,y9,o5,t3,t2,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,j1,j4,q1]
    ·rcases h.vCases with q1|⟨q1,q4,j0,q5,f7,f8⟩
     ·linarith only[o3,o8,o0,t3,t2,ut,lm,high.eq,high.w5,q6,wax0,wax1,wax2,q3,j1,j4,q1]
     ·exfalso;linarith only[o0,o5,high.w2,j7,q1,q4]
    ·linarith only[o3,o8,y9,o1,t3,t2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,j1,j4]
    ·linarith only[o3,o8,y9,o1,t3,t2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,j1,j4]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o3,o4,o8,o0,o1,t3,t2,y4,y6,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o3,o4,o8,o0,o1,t3,t2,y4,y6,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o8,y9,o5,t3,t5,t2,y8,y4,av,lm,la,high.eq,high.w2,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o8,y9,o5,t3,t5,t2,y8,y4,av,lm,la,high.eq,high.w2,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o8,y9,o5,o1,o7,t3,t5,t2,y8,y4,av,high.eq,high.w2,q6,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF3263x59
section ProofsLocalPay72PriceProofF3263x74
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
theorem pay72PriceProofF3263x74:Rules53 .f 32 ⟨30000003000,30000003000,-27785437411,7891783772,15095706379,-22987474151,-2964433299,0,4930306653,26580872922,407920485,2306089109,-10786444059,100,642318076,0,273905925⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y8:=h.pay.pos;have y9:=h.q.he.1;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o6:=h.q.hr;have t1:=h.limit;have t2:=h.cz;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o3,o5,t4,t5,t2,y8,y4,un,ue,ezr,erz,t0,l0,y0]
  ·rcases h.noGPay with q3|⟨q3,j1⟩|q3
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩
    ·linarith only[o3,o4,y9,o1,o6,h.q.ha,t2,y8,ezr,erz,t0,y0,q3,q4]
    ·linarith only[o3,o4,y9,o1,t2,t1,y8,ut,ez,t0,y0,q3,q1,q4]
    ·linarith only[o3,o4,y9,o1,o6,t2,t1,ut,erz,t0,y0,q3,q1,q5]
    ·linarith only[o3,o4,t2,t1,y4,re,ut,ez,ezr,erz,t0,y0,q3,q5]
    ·linarith only[o3,o4,o1,o6,t2,ut,ezr,erz,t0,y0,q3,q1,j0,q5]
    ·linarith only[o3,o4,t2,t1,y4,re,ut,ez,ezr,erz,t0,y0,q3,q5]
    ·linarith only[o3,o4,t2,t1,re,ut,ez,ezr,erz,t0,y0,q3,q1,q5]
   ·linarith only[o3,o4,y9,o1,o6,h.q.ha,t2,y8,h.pay.floor,ezr,erz,t0,y0,j1]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩
    ·linarith only[o3,o4,y9,o1,o6,t2,av,ez,ezr,erz,t0,y0,q3,q4]
    ·linarith only[o3,o4,o0,o5,t2,t1,y4,un,ez,ezr,t0,y0,q3,q4]
    ·linarith only[o3,o4,y9,o5,o1,o6,t2,t1,ut,erz,t0,y0,q1,q5]
    ·linarith only[o3,o4,o5,t2,t1,y4,un,ue,ez,ezr,erz,t0,y0,q5]
    ·linarith only[o3,o4,o1,h.q.ha,t2,re,ut,ue,erz,t0,y0,q1,j0,q5]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[o3,o4,y9,o5,o1,o6,t2,t1,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o5,o1,o6,t2,t1,ut,ue,erz,t0,y0,q1,q9]
     ·linarith only[o3,o4,y9,o5,o1,o6,t2,ut,erz,t0,y0,q1,q5,q2]
     ·linarith only[o3,o4,o5,o1,o6,t2,t1,ut,ue,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,y9,o5,o1,o6,t2,t1,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[o3,o4,y9,o5,o1,o6,t2,t1,ut,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,o5,o1,o6,t2,t1,ut,ue,erz,t0,y0,q1,q9]
     ·linarith only[o3,o4,y9,o5,o1,o6,t2,ut,erz,t0,y0,q1,q5,q2]
     ·linarith only[o3,o4,o5,o1,o6,t2,t1,ut,ue,erz,t0,y0,q1,q2]
     ·linarith only[o3,o4,y9,o5,o1,o6,t2,t1,ut,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
   ·exfalso;linarith only[o1,ez,kwz,tf,q3]
   ·rcases h.vCases with q1|⟨q1,q4,j0,q5,f7,f8⟩
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[o3,o4,o0,o5,t2,y8,y4,ut,uk,kwz,y0,q1,q2]
     ·rcases h.uCases with q0|⟨q0,q8,f2,g0,g1⟩
      ·rcases h.zeros60 with ⟨q7,j3⟩|⟨q7,j3⟩|⟨q7,j3,j8,f1⟩|⟨q7,j3,j8,f1⟩|⟨q7,j3,j8,f1⟩|⟨q7,j3,j8,f1⟩|⟨q7,j3,j8,f1⟩
       ·linarith only[o3,o4,o0,o5,t4,t5,t2,y8,y0,q3,q1,q2,q0,q7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f0|f0
        ·rcases step53 r (8) with j5|j5
         ·linarith only[o3,o4,o5,h.q.hK,t2,y8,y4,y0,q3,q1,q2,q0,j5]
         ·linarith only[o3,o4,o0,o5,t2,y8,y4,ay,y0,q1,q2,q0,j3,f0,j5]
        ·rcases step53 w (0) with j5|j5
         ·linarith only[o3,o4,o5,h.q.hK,t2,y8,y4,y0,q3,q1,q2,q0,j5]
         ·linarith only[o3,o4,o0,o1,t4,t5,t2,y8,y4,ez,tf,y0,q0,j5]
       ·linarith only[o3,o4,o0,o5,t4,t5,t2,y8,y4,tf,y0,q1,q0,j3,j8]
       ·linarith only[o3,o4,o0,o5,t4,t5,t2,y8,y4,tf,y0,q1,q0,j3,j8]
       ·linarith only[o3,o4,o0,o5,t4,t5,t2,y8,y4,tf,y0,q1,q0,j3,j8]
       ·linarith only[o3,o4,o0,o5,t4,t5,t2,y4,tf,y0,q1,q0,j3,j8,f1]
       ·linarith only[o3,o4,o0,o5,t4,t5,t2,y4,tf,y0,q1,q0,j3,j8,f1]
      ·rcases h.fix with q7|⟨q7,j3,j8⟩
       ·exfalso;linarith only[q8,q7]
       ·linarith only[o3,o4,o0,o5,t2,y8,uk,y0,q3,q1,q2,q0,f2,j8]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q2|⟨q2,q9⟩
     ·linarith only[o3,o4,o5,t2,y8,y4,tf,y0,q1,q5,f8,ve,q2]
     ·linarith only[o3,o4,o5,t2,y8,y4,kz,tf,y0,q1,f8,ve,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y8:=h.pay.pos;have y9:=h.q.he.1;have o4:=h.q.hL;have o5:=h.q.hi;have t2:=h.cz;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j2⟩|⟨j6,j2⟩
  ·rcases h.fix with q3|⟨q3,j1,j7⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[o4,y9,o5,h.q.ha,t4,t5,t2,y8,y4,ut,av,cm,hg,j2,q1,q2]
     ·linarith only[o4,o5,t4,t5,t2,y8,y4,ut,uv,cm,hg,ie,j6,j2,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[o4,y9,o5,h.q.ha,t4,t5,t2,y8,ut,av,cm,hg,j6,j2,q3,q2]
     ·linarith only[o4,o5,t4,t5,t2,y8,y4,ut,uv,cm,hg,ie,j6,j2,q2]
   ·rcases h.cash67 with q1|⟨q1,q4⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[o4,y9,o5,h.q.hv.1,h.q.ha,t4,t5,t2,y8,av,cm,hg,j2,q3,q2,q0]
      ·linarith only[o4,y9,o5,t4,t5,t2,y8,um,cm,hg,j6,j2,q3,j1,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[o4,y9,o5,h.q.hv.1,h.q.ha,t4,t5,t2,y8,av,cm,hg,j6,j2,q3,q0]
      ·linarith only[o4,y9,o5,t4,t5,t2,y8,um,cm,hg,j6,j2,q3,j1,q0]
  ·rcases hf with q3|q3
   ·linarith only[o4,o5,t4,t5,t2,y8,y4,ut,uv,cm,hg,ie,j6,j2,q3]
   ·linarith only[o4,y9,o5,t4,t2,y8,y4,un,av,cm,hg,ie,ef,hw,j2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y8:=h.pay.pos;have y9:=h.q.he.1;have o1:=h.q.hv.1;have o3:=h.q.hc;have o5:=h.q.hi;have t2:=h.cz;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[o3,y9,o5,o1,h.q.ha,t4,t5,t2,y8,y4,av,hg,hk,hL,wax0,wax1,q3]
    ·linarith only[o3,o5,t4,t5,t2,y8,y4,ut,uv,hg,ie,hk,hL,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[o3,y9,o5,o1,h.q.ha,t4,t5,t2,y8,y4,av,hg,hk,wax0,wax1,wax3,q3]
    ·linarith only[o3,o5,t4,t5,t2,y8,y4,ut,uv,hg,ie,hk,wax0,wax1,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[o3,y9,o5,o1,h.q.ha,t4,t5,t2,y8,y4,av,hg,hk,wax0,wax1,wax3,q3]
    ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
     ·linarith only[o3,h.q.he.2,h.q.hv.2,t4,t5,t2,y8,um,ut,hg,hk,wax0,wax1,wax3,q3,q1]
     ·rcases step53 w (10) with q2|q2
      ·linarith only[o3,y9,o5,t2,y8,ut,uv,ie,hk,q6,wax1,wax3,q1,q2]
      ·linarith only[o3,o1,t2,y8,um,ut,ie,hk,hs,q6,wax1,wax3,q1,q2]
   ·linarith only[o3,y9,o5,h.q.hs,t4,t5,t2,y8,y4,ur,hk,rv,q6,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[y9,o5,h.q.hr,h.q.ha,t4,t5,t2,y8,y4,av,uk,cm,hs,lmu,q6,y,q3]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q6,q1]
    ·linarith only[y9,o5,t4,t5,t2,y8,y4,ur,ie,hk,rv,lmu,q6,y,q3,q4]
    ·rcases nearDiv53 nuq with q2|⟨q2,q9⟩
     ·linarith only[o5,t2,y8,y4,ut,uv,ie,hk,hs,lmu,y,q3,q1,q4,q2]
     ·linarith only[y9,o5,h.q.hs,t4,t5,t2,y8,y4,ur,hk,rv,y,q1,q4,q2,q9]
    ·linarith only[y9,o5,t4,t5,t2,y8,ut,uk,ur,cm,hk,rv,lmu,y,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have y6:=h.pay.floor;have y8:=h.pay.pos;have y9:=h.q.he.1;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o7:=h.q.ha;have t2:=h.cz;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o1,o2,o7,t4,t5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o1,o2,o7,t4,t5,hg,hw,high.eq,wax0]
   ·linarith only[o3,o1,o7,t4,t5,t2,y8,y4,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q3|q3
    ·rcases step53 r (28) with q1|q1
     ·exfalso;linarith only[o1,o2,o7,t4,t5,hg,high.eq,wax0,q1]
     ·linarith only[o3,o4,o5,o1,t4,t2,y8,ut,av,hg,la,high.eq,wax0,wax1,q3,q1]
    ·linarith only[o3,o4,y9,o5,t4,t5,t2,y8,ut,av,ie,high.eq,q6,wax0,wax1,q3]
   ·linarith only[o3,y9,o5,o1,o7,t4,t5,t2,y8,y4,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (22) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·exfalso;linarith only[o0,o1,o2,o7,t4,t5,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[o1,o7,t4,t5,hg,ie,high.eq,wax0,q3,q1]
    ·rcases h.vCases with q1|⟨q1,q4,j0,q5,f7,f8⟩
     ·rcases h.uCases with q2|⟨q2,q9,f9,g2,g3⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
       ·linarith only[o3,o4,o5,t4,t5,t2,y8,y4,q6,wax0,wax2,q3,q1,q2,q0]
       ·linarith only[o3,o4,y9,o5,t4,t5,t2,y8,y4,q6,wax0,wax2,q1,q2,q0]
      ·linarith only[o3,o4,y9,o5,t4,t5,t2,y8,um,hg,high.eq,wax0,wax2,q1,q9,f9]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
      ·exfalso;linarith only[o0,hg,high.eq,wax0,q4,q5,q2]
      ·linarith only[o3,o4,o5,t2,y4,y6,ie,high.eq,q6,wax0,wax2,q1,q4,f8,q2]
   ·rcases h.mains60 high with ⟨q3,j1⟩|⟨q3,j1,j7,j4⟩|⟨q3,j1,j7,j4⟩|⟨q3,j1,j7,j4,f4⟩|⟨q3,j1,j7,j4,f4⟩
    ·rcases h.vCases with q1|⟨q1,q4,j0,q5,f7,f8⟩
     ·rcases h.cash67 with q2|⟨q2,q9⟩
      ·exfalso;linarith only[q3,q2]
      ·linarith only[o3,y9,o5,t2,av,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q3,q1,q9]
     ·exfalso;linarith only[q3,f7]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·rcases step53 p (53) with q2|q2
      ·exfalso;linarith only[o0,o1,o2,high.eq,q6,wax0,j1,j4,q1,q2]
      ·linarith only[o3,o7,t2,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,q3,j7,q1,q2]
     ·rcases h.vCases with q2|⟨q2,q9,f9,g2,g3,g7⟩
      ·rcases step53 p (79) with q0|q0
       ·linarith only[o3,t2,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,j1,j4,q1,q2,q0]
       ·linarith only[o3,y9,o5,t2,ut,high.eq,q6,wax0,wax1,wax2,q3,j1,q1,q2,q0]
      ·linarith only[o3,o5,t2,y4,ie,high.eq,q6,wax0,wax1,wax2,j4,q1,q2,q9,g7]
    ·rcases h.vCases with q1|⟨q1,q4,j0,q5,f7,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
      ·exfalso;linarith only[o0,o7,hg,lm,j1,q1,q2]
      ·linarith only[o3,o5,t2,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,j1,j4,q1,q2]
     ·exfalso;linarith only[o0,o5,high.w2,j7,q1,q4]
    ·linarith only[o3,y9,o1,t2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,j1,j4]
    ·linarith only[o3,y9,o1,t2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,j1,j4]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o3,o4,y9,t2,y4,y6,ut,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o3,o4,y9,t2,y4,y6,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,y9,o5,o1,t4,t5,t2,y8,ut,av,la,high.eq,high.w2,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,y9,o5,o1,t4,t5,t2,y8,ut,av,la,high.eq,high.w2,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,y9,o5,o1,o7,t4,t5,t2,y8,y4,av,high.eq,high.w2,q6,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF3263x74
section ProofsLocalPay72PriceProofF3263x34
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
theorem pay72PriceProofF3263x34:Rules53 .f 32 ⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,yn,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ur,yn,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with q3|⟨q3,j1,j7,j4,f4,f5⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,tf,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uk,yn,kz,kwz,y0,q3,q1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,kz,kwz,tf,y0,q3,f5,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j2⟩|⟨j6,j2⟩
  ·rcases hf with q3|q3
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,j2,q3,q1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,yn,cm,hg,j6,j2,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,j6,j2,q1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,yn,cm,hg,j6,j2,q1]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,j6,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.q.he.2;have o1:=h.q.hv.1;have o3:=h.q.hc;have o5:=h.q.hi;have t2:=h.cz;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[o3,o0,o5,o1,h.q.ha,t4,t5,t2,ut,av,yn,hg,hk,hL,wax0,wax1,q3]
    ·linarith only[o3,o0,o5,t4,t5,t2,un,ut,uv,yn,hg,hk,hL,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[o3,o0,o5,o1,h.q.ha,t4,t5,t2,ut,av,yn,hg,hk,wax0,wax1,wax3,q3]
    ·linarith only[o3,o0,o5,t4,t5,t2,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[o3,o0,o5,o1,h.q.ha,t4,t5,t2,ut,av,yn,hg,hk,wax0,wax1,wax3,q3]
    ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
     ·linarith only[o3,o0,t4,t5,t2,ut,uv,av,ay,hg,ie,hk,wax0,wax1,wax3,q3,q1]
     ·linarith only[o3,o5,t4,t5,t2,um,ut,uv,av,ay,ie,hk,q6,wax1,wax3,q1]
   ·linarith only[o3,o5,t4,t5,t2,un,ut,ue,yn,ie,hk,rv,q6,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[o0,o5,o1,h.q.ha,t4,t5,t2,ut,av,ue,yn,cm,hk,lmu,q6,y,q3]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·exfalso;linarith only[q6,q1]
    ·linarith only[o0,o5,t4,t5,t2,ut,uv,av,ue,ay,hk,rv,lmu,q6,y,q3,q4]
    ·rcases nearDiv53 nuq with q2|⟨q2,q9⟩
     ·linarith only[o0,o5,t4,t5,t2,un,ut,uv,yn,hk,lmu,y,q3,q1,q4,q2]
     ·linarith only[o5,t4,t5,t2,un,ut,ue,yn,ie,hk,rv,y,q1,q4,q2,q9]
    ·linarith only[o0,o5,t4,t5,t2,ut,uv,av,ue,ay,cm,hk,rv,lmu,y,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pole.1;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o7:=h.q.ha;have t2:=h.cz;have t3:=h.bi;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o1,h.q.hv.2,o7,t4,t5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o1,h.q.hv.2,o7,t4,t5,hg,hw,high.eq,wax0]
   ·linarith only[o3,o0,o1,t4,t5,t2,ut,av,yn,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o3,o4,o0,o5,o1,t4,t5,t2,ut,av,yn,hg,la,high.eq,wax0,wax1]
   ·linarith only[o3,o0,o5,o1,t4,t5,t2,ut,av,yn,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q3|⟨q3,j1,j7,j4,f4⟩
    ·rcases step53 r (22) with q1|q1
     ·linarith only[o3,o4,o1,o7,t4,t5,t2,y4,yn,hg,la,high.eq,wax0,wax2,q3,q1]
     ·linarith only[o3,o4,o0,o5,t4,t5,t2,y4,yn,hg,la,high.eq,wax0,wax2,q3,q1]
    ·linarith only[o3,o4,o0,o5,o1,t4,t5,t2,um,ay,hg,high.eq,wax0,wax2,j1,j7]
   ·rcases h.vCases with q3|⟨q3,j1,j7,j4,f4,f5⟩
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5⟩|⟨q1,q4,j0,q5,f7⟩|⟨q1,q4,j0,q5,f7⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·linarith only[o3,o0,o5,t3,t2,av,ay,lm,high.w5,q6,wax0,wax1,wax2,q3,q1,q2]
      ·rcases h.cash67 with q0|⟨q0,q8⟩
       ·exfalso;linarith only[q1,q0]
       ·rcases step53 r (21) with q7|q7
        ·linarith only[o3,o0,o1,o7,t3,t2,av,yn,hg,lm,high.w2,wax0,wax1,wax2,q2,q7]
        ·rcases h.uCases with f0|⟨f0,y1,g8,y2,y3⟩
         ·linarith only[o3,o0,o5,t3,t2,yn,lm,high.eq,q6,wax0,wax1,wax2,q3,q2,q7,f0]
         ·linarith only[o3,o0,o5,t3,t2,um,ay,lm,high.w5,q6,wax0,wax1,wax2,q3,q2,g8]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
      ·linarith only[o3,o0,o7,t3,t2,ut,yn,hg,lm,high.eq,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[o3,h.q.he.1,o5,t3,t2,ut,yn,high.eq,q6,wax0,wax1,wax2,q3,q1,q4,q2]
     ·rcases step53 r (21) with q2|q2
      ·exfalso;linarith only[o0,o7,hg,lm,q3,q4,q2]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
       ·exfalso;linarith only[o0,q2,q0]
       ·linarith only[o3,o5,t3,t2,ut,ay,lm,high.eq,q6,wax0,wax1,wax2,q3,q1,q4,q0]
     ·linarith only[o3,h.q.he.1,t3,t2,ut,ay,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q1,q4]
     ·linarith only[o3,h.q.he.1,t3,t2,ut,ay,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q1,q4]
    ·linarith only[o3,o0,o5,t3,t2,y4,yn,high.eq,high.w2,q6,wax0,wax1,wax2,q3,j1,f5]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o3,o4,o0,o5,t3,t2,ut,uv,av,ay,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o3,o4,o0,o5,t3,t2,ut,uv,av,ay,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o0,o5,t4,t5,t2,ut,av,yn,lm,la,high.eq,high.w2,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o0,o5,t4,t5,t2,ut,av,yn,lm,la,high.eq,high.w2,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o0,o5,t4,t5,t2,ut,av,yn,lm,la,high.eq,high.w2,q6,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF3263x34
