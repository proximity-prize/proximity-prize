import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofF12863x361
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
theorem pay72PriceProofF12863x361:Rules53 .f 512 ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w0:=h.q.hr;have w3:=h.q.hX;have w6:=h.limit;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t7,t9,w7,t2,o8,re,un,ezr,erz,kwz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[t3,t5,t6,w9,m0,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,t1,av,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w7,av,ezr,erz,az,t0,y0,q3,q9]
    ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ez,t0,y0,q3,q1,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[t7,t8,w3,t3,w0,w7,o8,un,ezr,hz.hw,t0,y0,j4,j0,q2]
     ·linarith only[t7,t8,w3,t3,t5,w7,w6,t1,ut,ez,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,ezr,t0,y0,q1,q2,q9]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j4,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,o8,un,ez,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w7,w6,ut,ez,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,hz.hw,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,ut,ez,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,o8,un,ez,ezr,t0,y0,j0,q9,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,o8,un,ez,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,o8,un,ez,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
    ·linarith only[t7,t8,w3,t5,t6,w0,w7,ut,ez,erz,t0,y0,q1,j4,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,o8,ut,ezr,erz,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,ut,ez,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t6,w0,w7,o8,un,ezr,t0,y0,q2,q9,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t6,w0,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t6,w0,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w7,w6,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,o8,un,ezr,erz,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,hz.hw,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,w0,w7,ut,ez,ezr,hz.hw,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t6,w0,w7,o8,un,ezr,t0,y0,j0,q9,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t6,w0,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t6,w0,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w7,w6,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q0]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
     ·exfalso;linarith only[t5,ez,kwz,tf,q2]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[t7,t8,w3,t4,w9,m0,w7,t2,ut,ez,kwz,y0,q3,q0,q4]
       ·rcases h.zeros60 with ⟨q7,f2⟩|⟨q7,f2⟩|⟨q7,f2,f8,g2⟩|⟨q7,f2,f8,g2⟩|⟨q7,f2,f8,g2⟩|⟨q7,f2,f8,g2⟩|⟨q7,f2,f8,g2⟩
        ·exfalso;linarith only[q3,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j3|j3
         ·rcases step53 r (128) with j6|j6
          ·linarith only[t7,t8,w3,h.q.hK,w7,t2,ut,tf,y0,q3,q1,q2,q0,j6]
          ·linarith only[t7,t8,w3,t9,w7,t2,ut,ay,ez,y0,q3,q0,q4,f2,j3,j6]
         ·rcases step53 w (0) with j6|j6
          ·linarith only[t7,t8,w3,t3,t9,w7,t2,ut,y0,q3,q2,q0,q4,j6]
          ·linarith only[t7,t8,w3,t4,t5,w9,m0,w7,t2,ut,ez,tf,y0,q3,j6]
        ·linarith only[t7,t8,w3,t5,t6,w9,m0,w7,t1,ut,ez,tf,y0,q3,f2,f8]
        ·linarith only[t7,t8,w3,t9,w9,m0,w7,ut,ez,tf,y0,q3,q0,f2,f8,g2]
        ·linarith only[t7,t8,w3,t5,t6,w9,m0,w7,t1,ut,ez,tf,y0,q3,f2,f8]
        ·linarith only[t7,t8,w3,t4,t5,w9,m0,w7,ut,ez,tf,y0,q3,f2,f8,g2]
        ·linarith only[t7,t8,w3,t5,t6,w9,m0,w7,ut,ez,tf,y0,q3,f2,f8,g2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[t7,t8,w3,t9,w7,t2,o8,tf,y0,q1,q0,f6,f4,ve]
    ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
     ·exfalso;linarith only[t4,t5,tf,q5,q2]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[t7,t8,w3,t4,w7,t2,ut,ez,kwz,y0,q3,q1,q0,q4]
       ·linarith only[t7,t8,w3,t9,w7,t2,ut,kwz,y0,q3,q1,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (64) with q4|q4
       ·exfalso;linarith only[tf,q5,q0,ve,q4]
       ·linarith only[t7,t8,w3,t9,w7,t2,o8,kz,y0,q5,q0,f4,ve,q4]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,q9,f3,j8,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
      ·exfalso;linarith only[t5,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q3,q2,q4]
       ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,t2,kwz,y0,q8,q2,q0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
      ·exfalso;linarith only[t5,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q4|q4
       ·linarith only[t7,t8,w3,t4,t9,w7,t2,uk,tf,y0,q8,q5,q2,f3,q4]
       ·rcases h.neg hz with q7|⟨q7,f2⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j3|j3
         ·exfalso;linarith only[um,q4,j3]
         ·linarith only[t7,t8,w3,t4,t9,w7,t2,um,uk,y0,q8,q0,q7,j3]
        ·linarith only[t7,t8,w3,t4,t9,w7,t2,um,kwz,y0,q8,q5,f3,q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j7⟩|⟨f1,j7⟩
  ·rcases hf with q3|q3
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,ie,j7,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,f1,j7,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,hw,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t3:=h.q.he.1;have t7:=h.q.hc;have t9:=h.q.hi;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w9,m0,w7,t2,o8,un,av,hg,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w9,m0,w7,t2,o8,un,av,hg,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w9,m0,w7,t2,o8,un,av,hg,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t7,t3,t9,w7,t2,ut,uk,ur,ie,hs,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t3,t9,h.q.ha,w9,m0,w7,t2,o8,un,av,cm,hs,hX,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t3,t9,w9,m0,w7,t2,ut,uv,cm,ie,hs,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q6,q2]
     ·linarith only[t3,t9,w7,t2,ut,uk,ur,ie,hs,rv,xmu,q6,y,q1,q5,q9]
     ·linarith only[t3,t9,w7,t2,ut,uk,ur,ie,hs,rv,xmu,y,q1,q5,q2,q9]
     ·linarith only[t3,t9,w7,t2,ut,uk,ur,ie,hs,rv,xmu,y,q3,q1,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w1:=h.q.ha;have w3:=h.q.hX;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·linarith only[t7,w3,t5,w9,m0,w7,t2,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t7,t8,w3,t3,t9,w9,w7,t2,o8,un,av,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[t7,t3,t9,w9,w7,t2,o8,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
     ·exfalso;linarith only[t4,t5,t6,w1,w9,m0,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[t5,w1,w9,m0,hg,ie,high.eq,wax0,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q5,j4,j0,g3⟩
     ·rcases h.vCases with q2|⟨q2,q9,f3,j8,g6,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
       ·linarith only[t7,t8,t9,w9,m0,w7,t2,o8,q6,wax0,wax1,wax2,q3,q1,q2,q0]
       ·rcases step53 w (666) with q4|q4
        ·linarith only[t7,t8,t3,t9,w7,t2,o8,q6,wax0,wax1,wax2,q1,q2,q0,q4]
        ·linarith only[t7,t8,t3,t5,w9,m0,w7,t2,o8,ie,q6,wax0,wax1,wax2,q1,q4]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
       ·exfalso;linarith only[t4,hg,high.eq,wax0,q9,j8,q0]
       ·linarith only[t7,t8,t9,w7,o8,t1,ie,high.eq,q6,wax0,wax1,wax2,q1,q2,q9,q0]
     ·rcases step53 k (333) with q2|q2
      ·rcases step53 e (0) with q0|q0
       ·exfalso;linarith only[t5,w9,m0,hg,ie,high.eq,wax0,j4,q2,q0]
       ·linarith only[t7,t8,w9,m0,w7,t2,um,uv,hg,high.eq,wax0,wax1,wax2,q5,j4,q2,q0]
      ·rcases h.fix with q0|⟨q0,j1,f5⟩
       ·exfalso;linarith only[q5,q0]
       ·rcases h.cash67 with q4|⟨q4,j9⟩
        ·exfalso;linarith only[q5,q4]
        ·linarith only[t7,t8,t3,t9,w7,t2,um,high.eq,q6,wax0,wax1,wax2,j4,q2,j1,j9]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[t7,w3,t3,t5,w7,t1,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q5]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
     ·rcases step53 p (1653) with q2|q2
      ·exfalso;linarith only[t4,t5,t6,high.eq,q6,wax0,q8,j2,q1,q2]
      ·linarith only[t7,w3,w1,w7,ut,hg,ie,lm,high.eq,high.w2,wax0,wax1,wax2,q3,q1,q2]
     ·linarith only[t7,w3,t3,t9,w7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q8,j2,q1]
    ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
     ·linarith only[t7,w3,t4,w7,ut,lm,high.eq,high.w5,q6,wax0,wax1,wax2,q3,q8,j2,q1]
     ·exfalso;linarith only[t4,t9,high.w2,j5,q1,q5]
    ·linarith only[t7,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
    ·linarith only[t7,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
     ·linarith only[t7,t8,w3,t5,t6,w7,t1,av,ie,lm,high.eq,high.w2,q6,wax0,y7,q8]
     ·linarith only[t7,t8,w3,t3,t5,w7,ut,ie,high.eq,high.w2,q6,wax0,y7,q3,q8,j2]
     ·linarith only[t7,t8,w3,t4,w7,ut,ie,lm,high.eq,high.w2,high.w5,q6,wax0,y7,q3,j2]
     ·linarith only[t7,t8,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,y7,q3,q8,j2]
     ·linarith only[t7,t8,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,y7,q3,q8,j2]
    ·linarith only[t7,t8,w3,t5,t6,w7,t1,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q3|⟨q3,q8⟩|q3
   ·linarith only[t8,w3,t3,t9,w9,w7,t2,o8,un,av,ie,la,high.eq,q6,f0,y,q3]
   ·linarith only[w3,t3,t9,w9,w7,t2,o8,un,av,ie,la,high.eq,q6,f0,y,q3,q8]
   ·linarith only[t8,w3,t5,t6,w7,t1,ut,av,ie,lm,high.eq,high.w2,q6,f0,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,w9,w7,t2,o8,un,av,lm,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,w1,w9,m0,w7,t2,o8,av,lm,high.eq,high.w2,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x361
section ProofsLocalPay72PriceProofF12863x312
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
theorem pay72PriceProofF12863x312:Rules53 .f 256 ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w0:=h.q.hr;have w3:=h.q.hX;have w6:=h.limit;have w7:=h.cz;have w8:=h.bi;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t7,t9,h.q.hs,w8,w7,t2,o8,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[t3,t5,t6,w9,m0,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[t7,t8,w3,t5,w0,w8,w7,t1,ur,ue,erz,az,hz.hw,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[t7,t8,w3,t5,w0,w8,w7,ur,ezr,erz,az,hz.hw,t0,y0,q3,q9]
    ·linarith only[t7,t8,w3,t4,t9,w8,w7,w6,o8,un,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[t7,t8,w3,t3,t9,t5,w0,w8,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w8,w7,w6,ut,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t5,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q9]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w8,w7,ut,erz,t0,y0,q1,j4,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w8,w7,w6,o8,un,ezr,erz,t0,y0,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w8,w7,w6,o8,un,ezr,erz,t0,y0,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q1,q4]
       ·exfalso;linarith only[q5,q4]
       ·linarith only[t7,t8,w3,t3,t9,w0,w8,w7,ut,erz,hz.hw,t0,y0,q1,q0,q4]
       ·linarith only[t7,t8,w3,t3,t6,w0,w8,w7,w6,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[t7,t8,w3,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4,j9]
       ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,ut,erz,t0,y0,q1,j4,j0,q4]
       ·linarith only[t7,t8,w3,t6,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[t7,t8,w3,t5,t6,w0,w8,w7,w6,ut,erz,t0,y0,q1,q2,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q1,q4]
       ·exfalso;linarith only[q5,q4]
       ·linarith only[t7,t8,w3,t9,w0,w8,w7,ut,ezr,erz,t0,y0,q1,q2,j1,q4]
       ·linarith only[t7,t8,w3,t3,t6,w0,w8,w7,w6,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[t7,t8,w3,t6,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q2,j9]
       ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,ut,erz,t0,y0,q1,j4,j0,q4]
       ·linarith only[t7,t8,w3,t6,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[t7,t8,w3,t5,t6,w0,w8,w7,w6,ut,erz,t0,y0,q1,q2,q4]
      ·linarith only[t7,t8,w3,t9,w0,w8,w7,ut,av,erz,t0,y0,q1,j0,q2,q0]
      ·linarith only[t7,t8,w3,t6,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w8,w7,w6,ut,erz,t0,y0,q1,q2,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w8,w7,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w8,w7,ut,ezr,erz,t0,y0,q1,q2,j1]
      ·linarith only[t7,t8,w3,t5,w0,h.q.ha,w8,w7,ut,erz,t0,y0,q1,j4,j0,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w8,w7,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t5,w0,w8,w7,re,ut,ue,erz,t0,y0,q1,q2,q0]
    ·linarith only[t7,t8,w3,t5,w0,w8,w7,re,ut,ez,erz,t0,y0,q1,j4,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w8,w7,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,w0,w8,w7,w6,re,ut,ez,ezr,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,ut,ez,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w8,w7,ut,ezr,erz,t0,y0,q1,q9,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w8,w7,w6,ut,ez,ezr,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w8,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,w0,w8,w7,w6,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,w6,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w8,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,w6,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w8,w7,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,w8,w7,o8,un,ez,ezr,erz,hz.hw,t0,y0,j0,q0]
      ·linarith only[t7,t8,w3,w0,w8,w7,w6,re,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w8,w7,w6,o8,un,ez,ezr,erz,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w8,w7,ut,ezr,erz,t0,y0,q1,q9,q0]
      ·linarith only[t7,t8,w3,t3,t6,w0,w8,w7,w6,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w8,w7,w6,ut,ez,ezr,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w8,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,w0,w8,w7,w6,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w8,w7,w6,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w8,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w8,w7,w6,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w8,w7,w6,ut,ez,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with q3|⟨q3,q8,j5,j2,f7,y1⟩
   ·rcases h.fix with q1|⟨q1,q5,j4⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·exfalso;linarith only[t5,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
      ·linarith only[t7,t8,w3,t4,t9,h.q.hK,w8,w7,t2,ut,kwz,y0,q3,q1,q0]
      ·rcases h.zeros60 with ⟨q4,j9⟩|⟨q4,j9⟩|⟨q4,j9,f9,g0⟩|⟨q4,j9,f9,g0⟩|⟨q4,j9,f9,g0⟩|⟨q4,j9,f9,g0⟩|⟨q4,j9,f9,g0⟩
       ·exfalso;linarith only[q1,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 w (0) with j3|j3
         ·linarith only[t7,t8,w3,t9,h.q.hK,w8,w7,t2,ut,y0,q3,q1,q2,q0,j3]
         ·linarith only[t7,t8,w3,h.q.hK,m0,w7,t2,ut,ay,ez,y0,q3,q1,q2,j9,q7,j3]
        ·rcases step53 w (0) with j3|j3
         ·linarith only[t7,t8,w3,t9,h.q.hK,w8,w7,t2,ut,y0,q3,q1,q2,q0,j3]
         ·linarith only[t7,t8,w3,t4,t5,w9,m0,w7,t2,ut,ez,tf,y0,q1,j3]
       ·linarith only[t7,t8,w3,t4,w9,m0,w7,t1,ut,ez,tf,y0,q3,q1,j9,f9]
       ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,ut,tf,y0,q3,q1,j9,f9,g0]
       ·linarith only[t7,t8,w3,t4,w9,m0,w7,t1,ut,ez,tf,y0,q3,q1,j9,f9]
       ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,ut,tf,y0,q3,q1,j9,f9,g0]
       ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,ut,tf,y0,q3,q1,j9,f9,g0]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases h.uCases with q0|⟨q0,j1,f5,f6,g4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
       ·exfalso;linarith only[t5,ez,kwz,tf,q4]
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exfalso;linarith only[q1,q0,q7]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j3|j3
         ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,t2,kwz,y0,q3,q0,q7,j3]
         ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,t2,y0,q3,q0,q4,q7,j3]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
       ·exfalso;linarith only[t5,ez,kwz,tf,q4]
       ·rcases step53 T (15) with q7|q7
        ·rcases h.neg hz with j3|⟨j3,y3⟩
         ·rcases step53 T (10) with j6|j6
          ·linarith only[t7,t8,w3,t4,t9,w8,w7,uk,tf,y0,q3,q9,q0,f5,j3,j6]
          ·linarith only[t7,t8,w3,t4,t9,w8,w7,t2,uk,tf,y0,q3,q0,j3,j6]
         ·rcases splitGap53 h.modT (by decide) (3) with j6|j6
          ·rcases splitMultiple53 hb0 (by decide) (-2) with g5|g5
           ·linarith only[t7,t8,w3,t4,t9,w8,w7,um,kwz,y0,q3,q9,f5,j3,j6,g5]
           ·linarith only[t7,t8,w3,t9,w8,w7,um,kwz,y0,q3,q9,f5,q4,j3,j6,g5]
          ·exfalso;linarith only[q0,q7,j6]
        ·rcases splitGap53 h.modT (by decide) (3) with j3|j3
         ·exfalso;linarith only[um,q7,j3]
         ·linarith only[t7,t8,w3,t4,t9,w8,w7,t2,um,uk,kwz,y0,q3,q4,j3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
    rcases h.neg hz with q1|⟨q1,q5⟩
    ·linarith only[t7,t8,w3,t9,w8,w7,t2,o8,tf,y0,q3,j2,y1,ve,q1]
    ·linarith only[t7,t8,w3,t9,w8,w7,t2,o8,kz,tf,y0,q3,y1,ve,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pos;have t3:=h.q.he.1;have t8:=h.q.hL;have t9:=h.q.hi;have w3:=h.q.hX;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j7⟩|⟨f1,j7⟩
  ·rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[t8,w3,t3,t9,h.q.ha,w9,m0,w7,t2,ut,cm,hg,ie,j7,q3,q1,q2]
     ·linarith only[t8,w3,t9,w9,m0,w7,t2,ut,uv,cm,hg,ie,f1,j7,q3,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[t8,w3,t3,t9,h.q.ha,w9,m0,w7,t2,ut,cm,hg,ie,f1,j7,q3,q2]
     ·linarith only[t8,w3,t9,w9,m0,w7,t2,ut,uv,cm,hg,ie,f1,j7,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[t8,w3,t3,t9,h.q.ha,w9,m0,w7,t2,av,cm,hg,j7,q3,q8,q2,q0]
      ·linarith only[t8,w3,t3,t9,w9,m0,w7,t2,um,cm,hg,f1,j7,q3,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[t8,w3,t3,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,av,cm,hg,f1,j7,q3,q0]
      ·linarith only[t8,w3,t3,t9,w9,m0,w7,t2,um,cm,hg,f1,j7,q3,q8,q0]
  ·linarith only[t8,w3,t3,t9,w9,m0,w7,t2,ut,uv,cm,hg,ie,gr,f1,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t3:=h.q.he.1;have t7:=h.q.hc;have t9:=h.q.hi;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t7,t9,h.q.hr,h.q.hs,h.bi,w7,t2,o8,ur,ue,ie,hk,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t3,t9,h.q.ha,w9,m0,w7,t2,o8,av,ur,cm,ie,hs,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t3,t9,w9,m0,w7,t2,ut,uv,cm,ie,hk,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q6,q2]
     ·linarith only[t9,h.q.hr,h.q.hs,h.bi,w7,t2,o8,ur,ue,ie,hk,xmu,q6,y,q1,q5,q9]
     ·linarith only[t9,h.q.hr,h.q.hs,h.bi,w7,t2,o8,ur,ue,ie,hk,xmu,y,q1,q5,q2,q9]
     ·linarith only[t9,h.q.hs,h.bi,m0,w7,t2,o8,ur,ue,cm,ie,hk,xmu,y,q3,q1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w1:=h.q.ha;have w3:=h.q.hX;have w7:=h.cz;have w8:=h.bi;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·linarith only[t7,w3,t5,w9,m0,w7,t2,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t7,t8,w3,t3,t9,t5,w9,w7,t2,o8,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t7,t3,t9,t5,w9,w7,t2,o8,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
    ·rcases step53 k (165) with q1|q1
     ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,high.eq,wax0,q1]
     ·linarith only[t7,t8,t5,w9,w7,t2,o8,un,av,hg,la,high.eq,wax0,wax1,wax2,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q5,j4,j0,g3⟩
     ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,f3,j8⟩|⟨q2,q9,f3,j8⟩
      ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,ie,q6,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[t7,t8,t3,t9,w8,w7,t2,o8,ie,high.eq,q6,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,o8,hg,ie,high.eq,wax0,wax1,wax2,q1,q9]
      ·linarith only[t7,t8,t4,t5,w9,m0,w7,o8,t1,hg,ie,high.eq,wax0,wax1,wax2,q1,f3]
     ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,um,uv,hg,high.eq,wax0,wax1,wax2,q5,j4]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[t7,w3,t3,t9,w8,w7,t1,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q5]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q2|q2
      ·exfalso;linarith only[t5,t6,w1,hg,lm,high.eq,q8,q2]
      ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
       ·rcases step53 p (798) with q4|q4
        ·exfalso;linarith only[t4,t5,t6,high.eq,q6,wax0,q8,j2,q1,q4]
        ·rcases step53 k (213) with q7|q7
         ·linarith only[t7,w3,w8,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,j5,q1,q2,q0,q4,q7]
         ·linarith only[t7,w3,t9,w1,w8,w7,ut,q6,wax0,wax1,wax2,q3,j2,q1,q2,q0,q7]
       ·exfalso;linarith only[t4,t6,hg,high.eq,high.w2,q1,q0,j1]
     ·rcases h.vCases with q2|⟨q2,q9,f3,j8,g6,g9⟩
      ·rcases h.highCash64 high with ⟨q0,j1⟩|q0|⟨q0,j1,f5,f6⟩|⟨q0,j1,f5,f6⟩
       ·exfalso;linarith only[q3,q0]
       ·linarith only[t7,w3,t3,t9,w8,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,j2,q1,q2,q0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·exfalso;linarith only[ay,j1,q4]
        ·rcases step53 p (829) with q7|q7
         ·linarith only[t7,w3,w8,w7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q8,q1,q2,f6,q7]
         ·linarith only[t7,w3,t3,t9,w8,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,q8,q2,j1,q7]
       ·linarith only[t7,w3,t9,w8,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,q8,q1,q2,f5,f6]
      ·linarith only[t7,w3,t9,w8,w7,o8,ie,high.eq,q6,wax0,wax1,wax2,j2,q1,q2,q9,g9]
    ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
     ·rcases step53 k (213) with q2|q2
      ·exfalso;linarith only[t4,lm,high.eq,q6,wax0,q8,q1,q2]
      ·linarith only[t7,w3,t9,w1,w8,w7,ut,hg,high.eq,wax0,wax1,wax2,q3,j5,j2,q1,q2]
     ·exfalso;linarith only[t4,t9,high.w2,j5,q1,q5]
    ·linarith only[t7,w3,t3,t5,w8,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
    ·linarith only[t7,w3,t3,t5,w8,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t7,t8,w3,t3,t5,w8,w7,o8,t1,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[t7,t8,w3,t3,t5,w8,w7,o8,t1,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,w9,m0,w7,t2,o8,av,lm,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,w9,m0,w7,t2,o8,av,lm,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,w9,w7,t2,o8,un,av,ie,lm,la,high.eq,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x312
section ProofsLocalPay71PriceProofF12863x162y0r3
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
theorem pay71PriceProofF12863x162y0r3:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w0:=h.q.hr;have w3:=h.q.hX;have w6:=h.limit;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t7,t9,w7,t2,o8,h.oddLimit,un,ue,yn,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
    ·exfalso;linarith only[t3,t5,t6,w9,m0,az,hz.hw,t0,q1]
    ·exfalso;linarith only[q3,q1]
    ·rcases h.zeros60 with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,f3,j8⟩|⟨q2,q9,f3,j8⟩|⟨q2,q9,f3,j8⟩|⟨q2,q9,f3,j8⟩|⟨q2,q9,f3,j8⟩
     ·exfalso;linarith only[q3,q2]
     ·linarith only[t7,t8,w3,t6,w7,w6,o8,un,uv,ez,ezr,t0,y0,q1,q9]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q3,q0]
      ·exfalso;linarith only[q9,q0]
      ·linarith only[t7,t8,w3,t3,t9,w7,o8,ut,ezr,erz,hz.hw,t0,y0,j8,q0]
      ·rcases step53 r (21) with q4|q4
       ·rcases splitGap53 h.q.hp (by decide) (10) with q7|q7
        ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,ut,erz,t0,y0,q3,q0,q7]
        ·exfalso;linarith only[t3,q4,q7]
       ·linarith only[t7,t8,w3,t3,w7,t1,ut,ez,erz,hz.hw,t0,y0,q3,q0,q4]
      ·linarith only[t7,t8,w3,t3,t5,w7,w6,o8,un,ezr,erz,t0,y0,q0,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q3,f3,q0]
      ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q3,q0]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q3,q0]
      ·exfalso;linarith only[q9,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q3,q4]
       ·exfalso;linarith only[q9,q4]
       ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q3,q0,q4]
       ·linarith only[t7,t8,w3,t3,t5,w7,w6,ut,ez,erz,t0,y0,q3,j8,q4]
       ·linarith only[t7,t8,w3,t3,w7,w6,o8,ut,ez,ezr,erz,hz.hw,t0,y0,j9]
       ·linarith only[t7,t8,w3,t3,w0,w7,ut,ezr,erz,t0,y0,q3,f3,j8,q4]
       ·linarith only[t7,t8,w3,t3,w7,w6,o8,ut,ez,ezr,erz,hz.hw,t0,y0,q4]
       ·linarith only[t7,t8,w3,t3,w7,w6,o8,ut,ez,ezr,erz,hz.hw,t0,y0,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q3,q4]
       ·exfalso;linarith only[q9,q4]
       ·linarith only[t7,t8,w3,t3,t9,w0,w7,ut,ezr,erz,t0,y0,q3,j1,q4]
       ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q3,j8,q4]
       ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q3,j9]
       ·linarith only[t7,t8,w3,t3,w0,w7,ut,ezr,erz,t0,y0,q3,f3,j8,q4]
       ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q3,q4]
       ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q3,q4]
      ·linarith only[t7,t8,w3,t3,w0,w7,ut,av,ezr,erz,t0,y0,q3,j8,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q3,q4]
       ·exfalso;linarith only[q9,q4]
       ·linarith only[t7,t8,w3,t3,w0,w7,ut,ezr,erz,t0,y0,q3,j8,q0,q4]
       ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,erz,hz.hw,t0,y0,q3,j8,q4]
       ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q3,j9]
       ·linarith only[t7,t8,w3,t3,w0,w7,ut,ezr,erz,t0,y0,q3,f3,j8,q4]
       ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q3,q4]
       ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q3,q4]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q3,q0]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,ut,ez,erz,t0,y0,q3,f3,j8]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q3,q4]
       ·exfalso;linarith only[q9,q4]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
        ·exfalso;linarith only[q3,q7]
        ·exfalso;linarith only[q9,q7]
        ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q3,q4,q7]
        ·linarith only[t7,t8,w3,t3,t6,w7,w6,ut,hz.hw,t0,y0,q3,j8,q0,q7]
        ·linarith only[t7,t8,w3,w0,w7,w6,re,ut,hz.hw,t0,y0,q3,q0,q7,f2]
        ·linarith only[t7,t8,w3,t3,t6,w0,w7,ut,erz,t0,y0,q3,j8,q0,q7]
        ·linarith only[t7,t8,w3,t3,t6,w7,w6,re,ut,hz.hw,t0,y0,q3,q0,q7]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q7]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
        ·exfalso;linarith only[q3,q7]
        ·exfalso;linarith only[q9,q7]
        ·linarith only[t7,t8,w3,w0,w7,ut,ue,erz,hz.hw,t0,y0,q3,q0,j9,q7]
        ·linarith only[t7,t8,w3,t3,t6,w7,w6,ut,hz.hw,t0,y0,q3,q0,q4,q7]
        ·linarith only[t7,t8,w3,w0,w7,w6,ut,ez,erz,t0,y0,q3,q0,q7,f2]
        ·linarith only[t7,t8,w3,t3,t6,w0,w7,ut,erz,t0,y0,q3,j8,q0,q7]
        ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,t0,y0,q3,q0,q7]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q7]
       ·linarith only[t7,t8,w3,t3,t6,w0,w7,ut,erz,t0,y0,q3,j8,q0,q4]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
        ·exfalso;linarith only[q3,q7]
        ·exfalso;linarith only[q9,q7]
        ·linarith only[t7,t8,w3,t3,w0,w7,ut,erz,t0,y0,q3,j8,q0,q4,q7]
        ·linarith only[t7,t8,w3,t3,t6,w7,w6,ut,hz.hw,t0,y0,q3,q0,q4,q7]
        ·linarith only[t7,t8,w3,w0,w7,w6,ut,ez,erz,t0,y0,q3,q0,q7,f2]
        ·linarith only[t7,t8,w3,t3,t6,w0,w7,ut,erz,t0,y0,q3,j8,q0,q7]
        ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,t0,y0,q3,q0,q7]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q7]
       ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases h.zero67 with q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q3,q4]
       ·exfalso;linarith only[q9,q4]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,q4]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,j9]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,q4]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,q4]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,q4]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q3,q4]
       ·exfalso;linarith only[q9,q4]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
        ·exfalso;linarith only[q3,q7]
        ·exfalso;linarith only[q9,q7]
        ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q3,q4,q7]
        ·linarith only[t7,t8,w3,t3,t6,w7,w6,ut,hz.hw,t0,y0,q3,j8,q0,q7]
        ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,t0,y0,q3,q0,f2]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q3,j8,q7]
        ·linarith only[t7,t8,w3,t3,t6,w7,w6,re,ut,hz.hw,t0,y0,q3,q0,q7]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q7]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
        ·exfalso;linarith only[q3,q7]
        ·exfalso;linarith only[q9,q7]
        ·linarith only[t7,t8,w3,w0,w7,ut,ue,erz,hz.hw,t0,y0,q3,q0,j9,q7]
        ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,ut,erz,t0,y0,q3,q4,q7]
        ·linarith only[t7,t8,w3,w0,w7,w6,ut,ez,erz,t0,y0,q3,q0,q7,f2]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q3,j8,q7]
        ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,t0,y0,q3,q0,q7]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q7]
       ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q3,j8,q4]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
        ·exfalso;linarith only[q3,q7]
        ·exfalso;linarith only[q9,q7]
        ·linarith only[t7,t8,w3,t3,w0,w7,ut,erz,t0,y0,q3,j8,q0,q4,q7]
        ·linarith only[t7,t8,w3,t3,t6,w7,w6,ut,hz.hw,t0,y0,q3,q0,q4,q7]
        ·linarith only[t7,t8,w3,w0,w7,w6,ut,ez,erz,t0,y0,q3,q0,q7,f2]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q3,j8,q7]
        ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,t0,y0,q3,q0,q7]
        ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q7]
       ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q3,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases h.zero67 with q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q3,q4]
       ·exfalso;linarith only[q9,q4]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,q4]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,j9]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,q4]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,q4]
       ·linarith only[t7,t8,w3,t9,w7,o8,t0,y0,j8,q0,j1,f4,ve,vr,q4]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[t7,t8,w3,h.q.ha,w7,t1,ue,ezr,erz,az,hz.hw,t0,y0,q8,q5]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·exfalso;linarith only[t5,ez,kwz,tf,q2]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,t2,ut,kwz,y0,q3,q0,q4]
       ·rcases h.zeros60 with ⟨q7,f2⟩|⟨q7,f2⟩|⟨q7,f2,f8,g2⟩|⟨q7,f2,f8,g2⟩|⟨q7,f2,f8,g2⟩|⟨q7,f2,f8,g2⟩|⟨q7,f2,f8,g2⟩
        ·exfalso;linarith only[q3,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j3|j3
         ·rcases step53 w (0) with j6|j6
          ·linarith only[t7,t8,w3,t3,t9,w7,t2,ut,y0,q3,q2,q0,q4,j6]
          ·linarith only[t7,t8,w3,t5,w9,m0,w7,t2,ut,ay,y0,q3,q2,q4,f2,j3,j6]
         ·rcases step53 w (0) with j6|j6
          ·linarith only[t7,t8,w3,t3,t9,w7,t2,ut,y0,q3,q2,q0,q4,j6]
          ·linarith only[t7,t8,w3,t4,t9,t5,w9,m0,w7,t2,ut,tf,y0,q3,j6]
        ·linarith only[t7,t8,w3,t4,w9,m0,w7,t1,ut,ez,tf,y0,q3,q0,f2,f8]
        ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,ut,tf,y0,q3,q0,f2,f8,g2]
        ·linarith only[t7,t8,w3,t4,w9,m0,w7,t1,ut,ez,tf,y0,q3,q0,f2,f8]
        ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,ut,tf,y0,q3,q0,f2,f8,g2]
        ·linarith only[t7,t8,w3,t4,w9,m0,w7,ut,ez,tf,y0,q3,q0,f2,f8,g2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[t7,t8,w3,t9,w7,t2,o8,tf,y0,q1,q0,f6,f4,ve]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·exfalso;linarith only[t4,t5,tf,q5,q2]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[t7,t8,w3,t4,t9,w7,t2,ut,kwz,y0,q3,q1,q0,q4]
       ·linarith only[t7,t8,w3,t9,w7,t2,ut,kwz,y0,q3,q1,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (16) with q4|q4
       ·exfalso;linarith only[tf,q5,q0,ve,q4]
       ·linarith only[t7,t8,w3,t9,w7,t2,o8,kz,y0,q5,q0,f4,ve,q4]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,q9,f3,j8,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·exfalso;linarith only[t5,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q3,q2,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
        ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,t2,kwz,y0,q8,q2,q4,q7]
        ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,t2,y0,q8,q2,q0,q4,q7]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·exfalso;linarith only[t5,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q4|q4
       ·rcases step53 r (33) with q7|q7
        ·linarith only[t7,t8,w3,t4,t9,w7,uk,tf,y0,q8,q5,q2,f3,q4,q7]
        ·linarith only[t7,t8,w3,t4,t9,w7,t2,uk,tf,y0,q8,q5,q2,f3,q7]
       ·rcases h.neg hz with q7|⟨q7,f2⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j3|j3
         ·exfalso;linarith only[um,q4,j3]
         ·linarith only[t7,t8,w3,t4,t9,w7,t2,um,uk,y0,q8,q0,q7,j3]
        ·linarith only[t7,t8,w3,t4,t9,w7,t2,um,kwz,y0,q8,q5,f3,q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pos;have t8:=h.q.hL;have w3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j7⟩|⟨f1,j7⟩
  ·rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases hf with q1|q1
    ·linarith only[t8,w3,h.q.hv.2,h.q.hK,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,lf,j7,q3,q1]
    ·linarith only[t8,w3,h.q.hi,h.q.ha,h.b0,h.so,h.cz,t2,ut,av,cm,hg,ie,f1,j7,q3,q1]
   ·rcases hf with q1|q1
    ·linarith only[t8,w3,h.q.hv.2,h.q.ha,h.cz,t2,h.pay.floor,av,uk,cm,hg,ie,j7,q8,j5,q1]
    ·linarith only[t8,w3,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,t2,av,cm,hg,f1,j7,q3,q8,q1]
  ·linarith only[t8,w3,h.q.hi,h.b0,h.so,h.cz,t2,ut,uv,cm,hg,ie,gr,her,hw,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t3:=h.q.he.1;have t7:=h.q.hc;have t9:=h.q.hi;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,o8,un,av,hg,ie,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[t7,t9,h.q.hv.2,w9,m0,w7,t2,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,o8,un,av,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t9,h.q.hv.2,w9,m0,w7,t2,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,w9,m0,w7,t2,o8,un,av,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t9,h.q.hv.2,w9,m0,w7,t2,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t7,t3,t9,w9,m0,w7,t2,ut,ur,ie,hs,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t3,t9,w9,m0,w7,t2,o8,un,av,cm,ie,hs,hX,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t9,w9,m0,w7,t2,o8,ut,uv,cm,ie,hs,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q6,q2]
     ·linarith only[t3,t9,w9,m0,w7,t2,ut,ur,ie,hs,rv,xmu,q6,y,q1,q5,q9]
     ·linarith only[t3,t9,w9,m0,w7,t2,ut,ur,ie,hs,rv,xmu,y,q1,q5,q2,q9]
     ·linarith only[t9,w9,m0,w7,t2,ut,ur,cm,ie,hs,rv,xmu,y,q3,q1,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w3:=h.q.hX;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t5,h.q.hv.2,h.q.ha,w9,m0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t5,h.q.hv.2,h.q.ha,w9,m0,hg,hw,high.eq,wax0]
   ·linarith only[t7,w3,t5,w9,m0,w7,t2,o8,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t7,t8,w3,t3,t9,w9,m0,w7,t2,o8,un,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[t7,t3,t9,w9,m0,w7,t2,o8,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q3|q3
    ·linarith only[t7,t8,t5,w9,m0,w7,t2,o8,un,av,hg,ie,high.eq,wax0,wax1,wax2,q3]
    ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
     ·rcases h.uCases with q2|⟨q2,q9,f3,j8,g6⟩
      ·rcases step53 a (0) with q0|q0
       ·linarith only[t7,t8,t3,t9,w7,t2,o8,high.eq,q6,wax0,wax1,wax2,q3,q1,q2,q0]
       ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,o8,hg,high.eq,wax0,wax1,wax2,q1,q2,q0]
      ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,um,hg,high.eq,wax0,wax1,wax2,q1,q9,f3]
     ·linarith only[t7,t8,t9,w9,m0,w7,t2,o8,hg,ie,high.eq,wax0,wax1,wax2,q1,q5,g8]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[t7,w3,t3,t9,w7,t1,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q5]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
     ·rcases step53 p (373) with q2|q2
      ·exfalso;linarith only[t4,t5,h.q.hv.2,high.eq,q6,wax0,q8,j2,q1,q2]
      ·linarith only[t7,w3,t4,h.q.ha,w7,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,q3,q1,q2]
     ·rcases h.vCases with q2|⟨q2,q9,f3,j8,g6,g9⟩
      ·linarith only[t7,w3,t3,t9,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,q8,j2,q1,q2]
      ·linarith only[t7,w3,t9,w7,o8,ie,high.eq,q6,wax0,wax1,wax2,j2,q1,q2,q9,g9]
    ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
     ·linarith only[t7,w3,t4,w7,ut,lm,high.eq,high.w5,q6,wax0,wax1,wax2,q3,q8,j2,q1]
     ·exfalso;linarith only[t4,t9,high.w2,j5,q1,q5]
    ·linarith only[t7,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
    ·linarith only[t7,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
     ·linarith only[t7,t8,w3,t3,t5,w7,t1,av,ie,lm,high.eq,high.w2,q6,wax0,y7,q8]
     ·linarith only[t7,t8,w3,t3,t9,t5,w7,ut,high.eq,high.w2,q6,wax0,y7,q3,q8,j2]
     ·linarith only[t7,t8,w3,t9,w7,ut,uv,ie,high.eq,high.w2,high.w5,q6,wax0,y7,q3,j2]
     ·linarith only[t7,t8,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,y7,q3,q8,j2]
     ·linarith only[t7,t8,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,y7,q3,q8,j2]
    ·linarith only[t7,t8,w3,t3,t5,w7,t1,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,w9,m0,w7,t2,o8,un,av,lm,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,w9,m0,w7,t2,o8,un,av,lm,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,t5,h.q.ha,w9,m0,w7,t2,o8,av,high.eq,high.w2,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x162y0r3
section ProofsLocalPay72PriceProofF12863x330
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
theorem pay72PriceProofF12863x330:Rules53 .f 256 ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w0:=h.q.hr;have w3:=h.q.hX;have w6:=h.limit;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t7,t9,w9,m0,w7,t2,o8,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[t3,t5,t6,w9,m0,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[t7,t8,w3,t3,t9,t5,w0,h.q.ha,w7,t1,ur,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[t7,t8,w3,t3,t9,t5,h.q.ha,w7,av,ur,erz,t0,y0,q3,q9]
    ·linarith only[t7,t8,w3,t4,t9,w7,w6,o8,un,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q9]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j4,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,o8,un,ezr,erz,t0,y0,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,o8,un,ezr,erz,t0,y0,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q1,q4]
       ·exfalso;linarith only[q5,q4]
       ·linarith only[t7,t8,w3,t3,t9,w0,w7,ut,erz,hz.hw,t0,y0,q1,q0,q4]
       ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[t7,t8,w3,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4,j9]
       ·linarith only[t7,t8,w3,t3,w7,o8,un,ezr,erz,hz.hw,t0,y0,j4,j0,q4]
       ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q1,q4]
       ·exfalso;linarith only[q5,q4]
       ·linarith only[t7,t8,w3,t9,w0,w7,ut,ezr,erz,t0,y0,q1,q2,j1,q4]
       ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,j9]
       ·linarith only[t7,t8,w3,t3,t5,w0,w7,ut,erz,t0,y0,q1,j4,j0,q4]
       ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2,q4]
      ·linarith only[t7,t8,w3,t9,w0,w7,ut,av,erz,t0,y0,q1,j0,q2,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,w7,ut,ezr,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w7,ut,ezr,erz,t0,y0,q1,q2,j1]
      ·linarith only[t7,t8,w3,t5,w0,h.q.ha,w7,ut,erz,t0,y0,q1,j4,j0,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w7,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,ut,ue,erz,t0,y0,q1,q2,q0]
    ·linarith only[t7,t8,w3,t5,w0,w7,re,ut,ez,erz,t0,y0,q1,j4,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w7,w6,o8,un,ez,ezr,erz,hz.hw,t0,y0,j1]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w7,ut,ezr,erz,t0,y0,q1,q9,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,w7,o8,un,ez,ezr,erz,hz.hw,t0,y0,j0,q0]
      ·linarith only[t7,t8,w3,t5,w7,w6,o8,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith only[t7,t8,w3,t3,t5,w7,w6,o8,un,ez,ezr,erz,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w7,ut,ezr,erz,t0,y0,q1,q9,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ez,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with q3|⟨q3,q8,j5,j2,f7,y1⟩
   ·rcases h.fix with q1|⟨q1,q5,j4⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·exfalso;linarith only[t5,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
      ·linarith only[t7,t8,w3,t4,w9,m0,w7,t2,ut,ez,kwz,y0,q3,q1,q0]
      ·rcases h.zeros60 with ⟨q4,j9⟩|⟨q4,j9⟩|⟨q4,j9,f9,g0⟩|⟨q4,j9,f9,g0⟩|⟨q4,j9,f9,g0⟩|⟨q4,j9,f9,g0⟩|⟨q4,j9,f9,g0⟩
       ·exfalso;linarith only[q1,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 w (0) with j3|j3
         ·linarith only[t7,t8,w3,t9,h.q.hK,w7,t2,ut,y0,q3,q1,q2,q0,j3]
         ·linarith only[t7,t8,w3,t5,w9,m0,w7,t2,ut,ay,y0,q1,q2,q0,j9,q7,j3]
        ·rcases step53 w (0) with j3|j3
         ·linarith only[t7,t8,w3,t9,h.q.hK,w7,t2,ut,y0,q3,q1,q2,q0,j3]
         ·linarith only[t7,t8,w3,t4,t5,w9,m0,w7,t2,ut,ez,tf,y0,q1,j3]
       ·linarith only[t7,t8,w3,t4,w9,m0,w7,t1,ut,ez,tf,y0,q3,q1,j9,f9]
       ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,ut,tf,y0,q3,q1,j9,f9,g0]
       ·linarith only[t7,t8,w3,t4,w9,m0,w7,t1,ut,ez,tf,y0,q3,q1,j9,f9]
       ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,ut,tf,y0,q3,q1,j9,f9,g0]
       ·linarith only[t7,t8,w3,t4,w9,m0,w7,ut,ez,tf,y0,q3,q1,j9,f9,g0]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases h.uCases with q0|⟨q0,j1,f5,f6,g4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
       ·exfalso;linarith only[t5,ez,kwz,tf,q4]
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exfalso;linarith only[q1,q0,q7]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j3|j3
         ·linarith only[t7,t8,w3,t4,w9,m0,w7,t2,ez,kwz,y0,q3,q0,q7,j3]
         ·linarith only[t7,t8,w3,t4,t9,w9,m0,w7,t2,y0,q3,q0,q4,q7,j3]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
       ·exfalso;linarith only[t5,ez,kwz,tf,q4]
       ·rcases step53 T (15) with q7|q7
        ·rcases h.neg hz with j3|⟨j3,y3⟩
         ·rcases step53 T (10) with j6|j6
          ·linarith only[t7,t8,w3,t4,t9,w7,uk,tf,y0,q3,q9,q0,f5,q4,j6]
          ·linarith only[t7,t8,w3,t4,t9,w7,t2,uk,y0,q3,q0,q4,j3,j6]
         ·rcases splitGap53 h.modT (by decide) (3) with j6|j6
          ·rcases splitMultiple53 hb0 (by decide) (-2) with g5|g5
           ·linarith only[t7,t8,w3,t4,t9,w7,um,kwz,y0,q3,q9,f5,j3,j6,g5]
           ·linarith only[t7,t8,w3,t9,w7,um,kwz,y0,q3,q9,f5,q4,j3,j6,g5]
          ·exfalso;linarith only[q0,q7,j6]
        ·rcases splitGap53 h.modT (by decide) (3) with j3|j3
         ·exfalso;linarith only[um,q7,j3]
         ·linarith only[t7,t8,w3,t4,t9,w7,t2,um,uk,kwz,y0,q3,q4,j3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
    rcases h.neg hz with q1|⟨q1,q5⟩
    ·linarith only[t7,t8,w3,t9,w7,t2,o8,tf,y0,q3,j2,y1,ve,q1]
    ·linarith only[t7,t8,w3,t9,w7,t2,o8,kz,tf,y0,q3,y1,ve,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t4:=h.q.he.2;have t6:=h.q.hv.2;have t8:=h.q.hL;have t9:=h.q.hi;have w3:=h.q.hX;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j7⟩|⟨f1,j7⟩
  ·rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[t8,w3,t4,t9,w9,m0,w7,t2,o8,un,uv,av,cm,hg,j7,q1,q2]
     ·linarith only[t8,w3,t4,t6,w9,m0,w7,t2,o8,un,uv,cm,hg,f1,j7,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[t8,w3,t4,t9,h.q.ha,w9,m0,w7,t2,ut,av,cm,hg,f1,j7,q3,q2]
     ·linarith only[t8,w3,t4,t6,w9,m0,w7,t2,o8,un,uv,cm,hg,f1,j7,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[t8,w3,t4,t9,h.q.ha,w9,m0,w7,t2,av,cm,hg,j7,q3,q8,q2,q0]
      ·linarith only[t8,w3,t4,t6,w9,m0,w7,t2,um,cm,hg,f1,j7,q3,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[t8,w3,t4,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,av,cm,hg,f1,j7,q3,q0]
      ·linarith only[t8,w3,t4,t6,w9,m0,w7,t2,um,cm,hg,f1,j7,q3,q8,q0]
  ·linarith only[t8,w3,t9,w9,m0,w7,t2,ut,uv,cm,hg,ie,gr,her,f1,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t4:=h.q.he.2;have t6:=h.q.hv.2;have t7:=h.q.hc;have t9:=h.q.hi;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t7,t4,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[t7,t4,t9,t6,w9,m0,w7,t2,o8,uv,hg,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t4,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t4,t9,t6,w9,m0,w7,t2,o8,uv,hg,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t4,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t4,t9,t6,w9,m0,w7,t2,o8,uv,hg,hk,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t7,t9,w9,m0,w7,t2,o8,un,ur,ue,hk,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t4,t9,h.q.ha,w9,m0,w7,t2,o8,un,av,ue,cm,hs,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t4,t9,t6,w9,m0,w7,t2,o8,uv,cm,hk,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q6,q2]
     ·linarith only[t9,w9,m0,w7,t2,o8,un,ur,ue,hk,rv,xmu,q6,y,q1,q5,q9]
     ·linarith only[t9,w9,m0,w7,t2,o8,un,ur,ue,hk,rv,xmu,y,q1,q5,q2,q9]
     ·linarith only[t9,w9,m0,w7,t2,o8,ur,ue,cm,hk,rv,xmu,y,q3,q1,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w1:=h.q.ha;have w3:=h.q.hX;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·linarith only[t7,w3,t5,w9,m0,w7,t2,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t7,t8,w3,t3,t9,t5,w9,w7,t2,o8,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t7,t3,t9,t5,w9,w7,t2,o8,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
    ·rcases step53 k (165) with q1|q1
     ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,high.eq,wax0,q1]
     ·rcases step53 i (0) with q2|q2
      ·exfalso;linarith only[t4,t5,w1,w9,hg,la,high.eq,wax0,q3,q2]
      ·linarith only[t7,t8,t4,t6,w1,w7,t2,ut,av,hg,high.eq,wax0,wax1,wax2,q1,q2]
    ·rcases h.uCases with q1|⟨q1,q5,j4,j0,g3⟩
     ·rcases h.vCases with q2|⟨q2,q9,f3,j8,g6,g9⟩
      ·rcases h.highCash64 high with ⟨q0,j1⟩|q0|⟨q0,j1,f5,f6⟩|⟨q0,j1,f5,f6⟩
       ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,q6,wax0,wax1,wax2,q3,q1,q2,q0]
       ·linarith only[t7,t8,t3,t9,w7,t2,o8,high.eq,q6,wax0,wax1,wax2,q3,q1,q2,q0]
       ·linarith only[t7,t8,t9,w9,m0,w7,t2,o8,hg,high.eq,wax0,wax1,wax2,q3,q1,q2,j1]
       ·linarith only[t7,t8,t4,t5,t6,w9,m0,w7,o8,t1,hg,high.eq,wax0,wax1,wax2,q1,f5]
      ·linarith only[t7,t8,t9,w7,t2,o8,ie,high.eq,q6,wax0,wax1,wax2,q3,q1,q2,q9]
     ·linarith only[t7,t8,t4,t9,w9,m0,w7,t2,um,uv,hg,high.eq,wax0,wax1,wax2,q5,j4]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[t7,w3,t9,w7,t1,uv,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q5]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
     ·exfalso;linarith only[t4,t5,t6,w1,hg,lm,q1]
     ·rcases step53 r (170) with q2|q2
      ·exfalso;linarith only[w1,hg,high.eq,q8,q1,q2]
      ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
       ·rcases step53 p (825) with q4|q4
        ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
         ·rcases step53 p (798) with j3|j3
          ·exfalso;linarith only[t4,t5,t6,high.eq,q6,wax0,q8,j2,q7,j3]
          ·rcases step53 k (213) with j6|j6
           ·linarith only[t7,w3,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,j5,q2,q0,q7,j3,j6]
           ·linarith only[t7,w3,t4,w1,w7,ut,q6,wax0,wax1,wax2,q3,j2,q0,q4,q7,j6]
         ·linarith only[t7,w3,t3,t9,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,q8,j2,q0,q7]
        ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
         ·linarith only[t7,w3,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,j5,j2,q2,q0,q4,q7]
         ·linarith only[t7,w3,t3,t9,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,q8,q0,q4,q7]
       ·linarith only[t7,w3,t4,t9,w7,o8,high.eq,high.w2,q6,wax0,wax1,wax2,j2,q0,j1,f4]
    ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
     ·rcases step53 i (0) with q2|q2
      ·rcases step53 k (213) with q0|q0
       ·exfalso;linarith only[lm,high.eq,q6,wax0,q8,q1,q2,q0]
       ·linarith only[t7,w3,t4,t9,w1,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,j2,q1,q0]
      ·exfalso;linarith only[t4,q8,q1,q2]
     ·exfalso;linarith only[t4,t9,high.w2,j5,q1,q5]
    ·linarith only[t7,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
    ·linarith only[t7,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t7,t8,w3,t6,w1,w7,o8,t1,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[t7,t8,w3,t6,w1,w7,o8,t1,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,t5,w9,m0,w7,t2,ut,av,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,t5,w9,m0,w7,t2,ut,av,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,w9,m0,w7,t2,o8,av,lm,la,high.eq,high.w2,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x330
section ProofsLocalPay71PriceProofF12863x192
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
theorem pay71PriceProofF12863x192:Rules53 .f 256 ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w0:=h.q.hr;have w3:=h.q.hX;have w6:=h.limit;have w7:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t7,t3,t9,w7,t2,o8,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[t3,t5,t6,h.b0,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,t1,av,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w7,um,ezr,erz,az,t0,y0,q3,q9]
    ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ez,t0,y0,q3,q1,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[t7,t8,w3,t5,t6,w7,ut,ezr,erz,hz.hw,t0,y0,q1,j0,q2]
     ·rcases step53 p (351) with q0|q0
      ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
       ·exfalso;linarith only[t3,t5,t6,w6,hz.hw,t0,q2,q0,q4]
       ·linarith only[t7,t8,w3,t3,t5,t6,w7,t1,ut,erz,az,t0,y0,q1,q4]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
       ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,ut,erz,t0,y0,q1,q2,q4]
       ·linarith only[t7,t8,w3,t3,t6,w7,t1,ut,erz,az,t0,y0,q1,q0,q4]
     ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,ezr,t0,y0,q1,q2,q9]
     ·linarith only[t7,t8,w3,t3,t6,w7,ut,erz,az,hz.hw,t0,y0,q1,j4,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,ut,ezr,hz.hw,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,ut,ezr,hz.hw,t0,y0,q1,q2]
    ·linarith only[t7,t8,w3,t5,t6,w7,w6,o8,un,ez,ezr,t0,y0,q3,j0]
    ·linarith only[t7,t8,w3,t5,t6,w7,ut,ez,erz,az,t0,y0,q1,j4,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[t7,t8,w3,t3,t6,w7,w6,ut,uv,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2,q9]
     ·linarith only[t7,t8,w3,t3,t6,w0,w7,ut,erz,hz.hw,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,hz.hw,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[t7,t8,w3,t3,t6,w7,w6,ut,erz,hz.hw,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2,q9]
     ·linarith only[t7,t8,w3,t3,t6,w0,w7,ut,erz,hz.hw,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,hz.hw,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·exfalso;linarith only[t5,ez,kwz,tf,q2]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[t7,t8,w3,t4,t9,h.b0,h.so,w7,t2,ut,kwz,y0,q3,q0,q4]
       ·linarith only[t7,t8,w3,t9,h.b0,h.so,w7,t2,ut,kwz,y0,q3,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[t7,t8,w3,t9,w7,t2,o8,tf,y0,q1,q0,f6,f4,ve]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·exfalso;linarith only[t4,t5,tf,q5,q2]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[t7,t8,w3,t4,t9,w7,t2,ut,kwz,y0,q3,q1,q0,q4]
       ·linarith only[t7,t8,w3,t9,w7,t2,ut,kwz,y0,q3,q1,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (32) with q4|q4
       ·exfalso;linarith only[tf,q5,q0,ve,q4]
       ·linarith only[t7,t8,w3,t9,w7,t2,o8,kz,y0,q5,q0,f4,ve,q4]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,q9,f3,j8,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
      ·exfalso;linarith only[t5,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q3,q2,q4]
       ·linarith only[t7,t8,w3,t4,t9,h.b0,h.so,w7,t2,kwz,y0,q8,q2,q0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
      ·exfalso;linarith only[t5,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q4|q4
       ·linarith only[t7,t8,w3,t4,t9,w7,t2,uk,tf,y0,q8,q5,q2,f3,q4]
       ·linarith only[t7,t8,w3,t4,t9,w7,t2,um,uk,y0,q8,q5,f3,q0,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j7⟩|⟨f1,j7⟩
  ·rcases hf with q3|q3
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,ie,j7,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,f1,j7,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t3:=h.q.he.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t9:=h.q.hi;have w7:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w7,t2,o8,un,av,hg,hk,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[t7,t9,t6,w7,t2,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w7,t2,o8,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t9,t6,w7,t2,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w7,t2,o8,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t9,t6,w7,t2,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t7,t3,t9,w7,t2,ut,ur,ie,hk,hs,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t3,t9,h.q.ha,w7,t2,o8,un,av,cm,hk,hs,hX,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t9,t6,w7,t2,ut,uv,cm,ie,hk,hs,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q6,q2]
     ·linarith only[t3,t9,w7,t2,ut,ur,ie,hk,hs,rv,xmu,q6,y,q1,q5,q9]
     ·linarith only[t3,t9,w7,t2,ut,ur,ie,hk,hs,rv,xmu,y,q1,q5,q2,q9]
     ·linarith only[t9,w7,t2,ut,ur,ie,hk,hs,rv,xmu,y,q3,q1,q5,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w1:=h.q.ha;have w3:=h.q.hX;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·linarith only[t7,w3,t5,w1,w9,m0,w7,t2,o8,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t7,t8,w3,t3,t9,w1,w9,m0,w7,t2,o8,un,av,hg,high.eq,wax0,wax1]
   ·linarith only[t7,t3,t9,w1,w9,m0,w7,t2,o8,un,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
    ·linarith only[t7,t8,t5,w1,w9,m0,w7,t2,o8,av,hg,la,high.eq,wax0,wax1,wax2,q3]
    ·rcases h.uCases with q1|⟨q1,q5,j4,j0,g3⟩
     ·linarith only[t7,t8,t9,t5,w9,m0,w7,t2,o8,ie,q6,wax0,wax1,wax2,q3,q1]
     ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,um,uv,hg,high.eq,wax0,wax1,wax2,q5,j4]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
      ·rcases splitGap53 h.modT (by decide) (87) with q0|q0
       ·rcases step53 r (170) with q4|q4
        ·exfalso;linarith only[t5,t6,w1,hg,ie,lm,q4]
        ·rcases h.vCases with q7|⟨q7,f2,f8,g2,o0,o7⟩
         ·rcases h.uCases with j3|⟨j3,y3,y5,o1,y4⟩
          ·rcases step53 a (0) with j6|j6
           ·linarith only[t7,w3,t9,w7,high.eq,q6,wax0,wax1,wax2,q5,q2,q0,q4,q7,j3,j6]
           ·linarith only[t7,w3,w7,lm,high.eq,q6,wax0,wax1,wax2,q5,q2,q0,q4,q7,j3,j6]
          ·exfalso;linarith only[t4,t5,t6,hg,lm,q2,y5]
         ·exfalso;linarith only[q3,o0]
       ·rcases step53 p (283) with q4|q4
        ·rcases step53 r (170) with q7|q7
         ·exfalso;linarith only[t5,t6,w1,hg,ie,lm,q7]
         ·rcases h.vCases with j3|⟨j3,y3,y5,o1,y4,o2⟩
          ·rcases h.uCases with j6|⟨j6,o3,y6,o4,o5⟩
           ·rcases step53 T (355) with g5|g5
            ·rcases splitGap53 h.modT (by decide) (88) with g1|g1
             ·exfalso;linarith only[t5,un,ie,lm,high.eq,q6,wax0,q5,q2,q4,q7,g1]
             ·exfalso;linarith only[un,g5,g1]
            ·rcases step53 k (212) with g1|g1
             ·exfalso;linarith only[t5,t6,ie,lm,high.eq,q6,wax0,g1]
             ·rcases step53 i (0) with g7|g7
              ·exfalso;linarith only[t1,high.eq,high.w5,q6,wax0,q2,q4,g1,g7]
              ·rcases step53 T (359) with y2|y2
               ·rcases splitGap53 h.modT (by decide) (89) with y8|y8
                ·exfalso;linarith only[t4,un,high.eq,q6,wax0,q5,q2,q4,g1,g7,y8]
                ·exfalso;linarith only[un,y2,y8]
               ·linarith only[t7,w3,t6,w7,t1,ie,high.eq,q6,wax0,wax1,wax2,q7,j3,j6,g1,y2]
           ·exfalso;linarith only[t4,t5,t6,hg,lm,q2,y6]
          ·exfalso;linarith only[un,q0,y4]
        ·rcases step53 r (170) with q7|q7
         ·exfalso;linarith only[t5,t6,w1,hg,ie,lm,q7]
         ·rcases h.vCases with j3|⟨j3,y3,y5,o1,y4,o2⟩
          ·rcases h.uCases with j6|⟨j6,o3,y6,o4,o5⟩
           ·rcases step53 T (352) with g5|g5
            ·rcases step53 p (286) with g1|g1
             ·rcases step53 i (0) with g7|g7
              ·exfalso;linarith only[t1,high.eq,high.w5,q6,wax0,q2,q7,g1,g7]
              ·rcases step53 k (212) with y2|y2
               ·exfalso;linarith only[t5,t6,ie,lm,high.eq,q6,wax0,y2]
               ·exfalso;linarith only[t4,un,high.eq,q6,wax0,q5,q2,g5,g1,g7,y2]
             ·rcases step53 i (0) with g7|g7
              ·linarith only[t7,w3,w7,t1,lm,high.eq,q6,wax0,wax1,wax2,q2,q0,q7,j3,j6,g7]
              ·linarith only[t7,w3,w7,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q7,j3,j6,g1,g7]
            ·rcases step53 i (0) with g1|g1
             ·linarith only[t7,w3,w7,t1,lm,high.eq,q6,wax0,wax1,wax2,q2,q7,j3,j6,g5,g1]
             ·linarith only[t7,w3,w7,ie,lm,high.eq,q6,wax0,wax1,wax2,q4,q7,j3,j6,g5,g1]
           ·exfalso;linarith only[t4,t5,t6,hg,lm,q2,y6]
          ·exfalso;linarith only[un,q0,y4]
      ·rcases h.uCases with q0|⟨q0,j1,f5,f6,g4⟩
       ·rcases step53 p (304) with q4|q4
        ·rcases step53 T (340) with q7|q7
         ·rcases step53 k (213) with j3|j3
          ·exfalso;linarith only[t5,un,ie,lm,high.eq,high.w5,q6,wax0,q5,q4,q7,j3]
          ·linarith only[t7,w3,w7,t1,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q5,q0,q4,q7,j3]
         ·rcases step53 k (213) with j3|j3
          ·linarith only[t7,w3,t5,w7,t1,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q5,q2,q0,j3]
          ·linarith only[t7,w3,t4,w7,t1,ie,high.eq,q6,wax0,wax1,wax2,q5,q2,q0,q4,j3]
        ·rcases step53 k (213) with q7|q7
         ·linarith only[t7,w3,t5,w7,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q5,q2,q0,q4,q7]
         ·linarith only[t7,w3,t9,w7,t1,ie,high.eq,high.w2,q6,wax0,wax1,wax2,q5,q2,q0,q7]
       ·rcases step53 k (213) with q4|q4
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·exfalso;linarith only[t5,ay,ie,lm,high.eq,q6,wax0,q2,q4,q7]
         ·rcases step53 r (172) with j3|j3
          ·exfalso;linarith only[t5,ya,hg,ie,lm,q2,q7,j3]
          ·rcases step53 e (0) with j6|j6
           ·exfalso;linarith only[t5,ie,high.w5,q6,wax0,q4,j3,j6]
           ·linarith only[t7,w3,w7,t1,uv,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q5,q0,j3,j6]
        ·linarith only[t7,w3,t3,t9,w7,t1,uv,high.eq,q6,wax0,wax1,wax2,q5,q0,f5,q4]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
     ·exfalso;linarith only[t4,t5,t6,w1,hg,lm,q1]
     ·rcases step53 r (170) with q2|q2
      ·exfalso;linarith only[w1,hg,high.eq,q8,q1,q2]
      ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
       ·rcases step53 p (798) with q4|q4
        ·linarith only[t7,w3,t5,t6,w7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,j5,j2,q4]
        ·rcases step53 i (0) with q7|q7
         ·linarith only[t7,w3,w7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2,q2,q0,q7]
         ·linarith only[t7,w3,w7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q8,q2,q0,q4,q7]
       ·linarith only[t7,w3,t6,w7,o8,ie,high.eq,high.w2,q6,wax0,wax1,wax2,j2,q0,j1,f4]
    ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
     ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,f3,j8⟩|⟨q2,q9,f3,j8⟩
      ·exfalso;linarith only[q3,q2]
      ·rcases step53 i (0) with q0|q0
       ·linarith only[t7,w3,t4,w7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,j2,q1,q2,q0]
       ·exfalso;linarith only[t4,q8,q1,q0]
      ·linarith only[t7,w3,t4,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,q8,q1,q9,f3,j8]
      ·rcases step53 i (0) with q0|q0
       ·linarith only[t7,w3,t4,w7,ut,lm,high.eq,high.w5,q6,wax0,wax1,wax2,q3,q1,j8,q0]
       ·exfalso;linarith only[t4,q8,q1,q0]
     ·exfalso;linarith only[t4,t9,high.w2,j5,q1,q5]
    ·linarith only[t7,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
    ·linarith only[t7,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
     ·linarith only[t7,t8,w3,t5,t6,w7,t1,av,ie,lm,high.eq,high.w2,q6,wax0,y7,q8]
     ·linarith only[t7,t8,w3,t5,t6,w7,ut,ie,high.eq,high.w2,q6,wax0,y7,q3,j5,j2]
     ·linarith only[t7,t8,w3,t4,w7,ut,uv,ie,high.eq,high.w2,high.w5,q6,wax0,y7,q3,j2]
     ·linarith only[t7,t8,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,y7,q3,q8,j2]
     ·linarith only[t7,t8,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,wax0,y7,q3,q8,j2]
    ·linarith only[t7,t8,w3,t5,t6,w7,t1,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q3|⟨q3,q8⟩|q3
   ·linarith only[t8,w3,t3,t9,w1,w9,m0,w7,t2,o8,un,av,high.eq,q6,f0,y,q3]
   ·linarith only[w3,t3,t9,w1,w9,m0,w7,t2,o8,un,av,high.eq,q6,f0,y,q3,q8]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0,g3⟩|⟨q1,q5,j4,j0,g3⟩
    ·linarith only[t8,w3,t4,t5,w7,t1,av,ie,lm,high.eq,high.w2,q6,f0,y,q3,q5]
    ·linarith only[t8,w3,t5,t6,w7,ut,ie,high.eq,high.w2,q6,f0,y,q3,q1,q5,j0]
    ·linarith only[t8,w3,t4,w7,ut,uv,ie,high.eq,high.w2,high.w5,q6,f0,y,q3,q1,j0]
    ·linarith only[t8,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,f0,y,q3,q1,q5,j0]
    ·linarith only[t8,w3,t3,t5,w7,ut,ie,lm,high.eq,q6,f0,y,q3,q1,q5,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q3|⟨q3,q8,j5⟩|q3
   ·linarith only[t8,w3,t3,t9,w1,w9,m0,w7,t2,o8,un,av,high.eq,q6,f0,y,q3]
   ·linarith only[t3,t9,w7,t2,o8,un,av,lm,high.eq,high.w2,q6,f0,y,q3,q8,j5]
   ·linarith only[t8,w3,t5,t6,w7,t1,ut,av,ie,lm,high.eq,high.w2,q6,f0,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t3,t9,t5,w7,t2,o8,t1,ut,av,high.eq,high.w2,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x192
section ProofsLocalPay72PriceProofF12863x370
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
theorem pay72PriceProofF12863x370:Rules53 .f 512 ⟨26893981675,26893981675,-29999997000,5907655557,18570138087,-24477777644,-1902237604,0,4024781671,5000,544476655,871413285,-12635047128,100,992536122,510505875,237779700⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w0:=h.q.hr;have w3:=h.q.hX;have w6:=h.limit;have w7:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t7,t9,h.b0,h.so,w7,t2,o8,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[t3,t5,t6,h.b0,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[t7,t8,w3,t3,t5,w0,w7,h.pay.floor,av,ur,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[t7,t8,w3,t5,w0,w7,ez,ezr,erz,az,hz.hw,t0,y0,q3,q9]
    ·linarith only[t7,t8,w3,t4,t9,w7,w6,o8,un,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q9]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j4,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,o8,un,ezr,erz,t0,y0,q2]
     ·linarith only[t7,t8,w3,t3,t5,t6,w7,w6,o8,un,ezr,erz,t0,y0,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q1,q4]
       ·exfalso;linarith only[q5,q4]
       ·linarith only[t7,t8,w3,t3,t9,w0,w7,ut,erz,hz.hw,t0,y0,q1,q0,q4]
       ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[t7,t8,w3,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4,j9]
       ·linarith only[t7,t8,w3,t3,w7,o8,un,ezr,erz,hz.hw,t0,y0,j4,j0,q4]
       ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j9⟩|q4|q4|q4
       ·exfalso;linarith only[q1,q4]
       ·exfalso;linarith only[q5,q4]
       ·linarith only[t7,t8,w3,t9,w0,w7,ut,ezr,erz,t0,y0,q1,q2,j1,q4]
       ·linarith only[t7,t8,w3,t3,t6,w0,w7,w6,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,j9]
       ·linarith only[t7,t8,w3,t3,t5,w0,w7,ut,erz,t0,y0,q1,j4,j0,q4]
       ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2,q4]
      ·linarith only[t7,t8,w3,t9,w0,w7,ut,av,erz,t0,y0,q1,j0,q2,q0]
      ·linarith only[t7,t8,w3,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,erz,t0,y0,q1,q2,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,w7,ut,ezr,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w7,ut,ezr,erz,t0,y0,q1,q2,j1]
      ·linarith only[t7,t8,w3,t5,w0,h.q.ha,w7,ut,erz,t0,y0,q1,j4,j0,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w7,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,ut,ue,erz,t0,y0,q1,q2,q0]
    ·linarith only[t7,t8,w3,t5,w0,w7,re,ut,ez,erz,t0,y0,q1,j4,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w7,w6,o8,un,ez,ezr,erz,hz.hw,t0,y0,j1]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w7,ut,ezr,erz,t0,y0,q1,q9,q0]
      ·linarith only[t7,t8,w3,t3,w7,w6,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t3,t9,t5,w0,w7,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q0,j1]
      ·linarith only[t7,t8,w3,t3,w7,o8,un,ez,ezr,erz,hz.hw,t0,y0,j0,q0]
      ·linarith only[t7,t8,w3,t5,w7,w6,o8,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith only[t7,t8,w3,t3,t5,w7,w6,o8,un,ez,ezr,erz,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,w3,t9,t5,w0,w7,ut,ezr,erz,t0,y0,q1,q9,q0]
      ·linarith only[t7,t8,w3,t3,w0,w7,w6,ut,ez,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,w3,t5,w0,w7,w6,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,w3,t3,t5,w0,w7,w6,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,w3,t3,t5,t6,w0,w7,ut,erz,t0,y0,q1,j0,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,w3,t5,t6,w0,w7,w6,ut,ez,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
    ·exfalso;linarith only[t5,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[t7,t8,w3,t4,t9,w7,t2,ut,ez,kz,kwz,y0,q3,q2]
     ·rcases h.neg hz with q0|⟨q0,j1⟩
      ·rcases h.vCases with q4|⟨q4,j9,f9,g0,o6,y9⟩
       ·linarith only[t7,t8,w3,t4,t9,h.b0,h.so,w7,t2,ut,y0,q3,q1,q2,q4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[t7,t8,w3,t9,w7,t2,o8,tf,y0,q0,q4,g0,y9,ve]
      ·rcases h.vCases with q4|⟨q4,j9,f9,g0,o6,y9⟩
       ·linarith only[t7,t8,w3,t9,w7,t2,ut,y0,q3,q1,q2,q0,j1,q4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[t7,t8,w3,t9,w7,t2,o8,kz,tf,y0,j1,q4,y9,ve]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,q9,f3,j8,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
      ·exfalso;linarith only[t5,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q3,q2,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
        ·linarith only[t7,t8,w3,t4,t9,h.q.hK,w7,t2,kwz,y0,q8,q2,q4,q7]
        ·linarith only[t7,t8,w3,t4,t9,h.b0,h.so,w7,t2,y0,q8,q2,q0,q4,q7]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
      ·exfalso;linarith only[t5,ez,kwz,tf,q0]
      ·rcases step53 T (15) with q4|q4
       ·rcases h.neg hz with q7|⟨q7,f2⟩
        ·rcases step53 T (10) with j3|j3
         ·linarith only[t7,t8,w3,t4,t9,w7,uk,tf,y0,q8,q5,q2,f3,q7,j3]
         ·rcases splitGap53 h.modT (by decide) (2) with j6|j6
          ·exfalso;linarith only[um,j3,j6]
          ·linarith only[t7,t8,w3,t4,t9,w7,t2,uk,tf,y0,q8,q2,q7,j6]
        ·rcases splitGap53 h.modT (by decide) (3) with j3|j3
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j6|j6
          ·linarith only[t7,t8,w3,t4,t9,w7,um,kwz,y0,q8,q5,f3,q7,j3,j6]
          ·linarith only[t7,t8,w3,t9,w7,um,kwz,y0,q8,q5,f3,q0,q7,j3,j6]
         ·exfalso;linarith only[q2,q4,j3]
       ·rcases splitGap53 h.modT (by decide) (3) with q7|q7
        ·exfalso;linarith only[um,q4,q7]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j3|j3
         ·linarith only[t7,t8,w3,t4,t9,w7,t2,um,uk,kwz,y0,q8,q7,j3]
         ·linarith only[t7,t8,w3,t4,t9,w7,t2,um,uk,y0,q8,q0,q7,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t4:=h.q.he.2;have t6:=h.q.hv.2;have t8:=h.q.hL;have t9:=h.q.hi;have w3:=h.q.hX;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j7⟩|⟨f1,j7⟩
  ·rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[t8,w3,t4,t9,w9,m0,w7,t2,o8,un,uv,av,cm,hg,j7,q1,q2]
     ·linarith only[t8,w3,t4,t6,w9,m0,w7,t2,o8,un,uv,cm,hg,f1,j7,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[t8,w3,t4,t9,h.q.ha,w9,m0,w7,t2,ut,av,cm,hg,f1,j7,q3,q2]
     ·linarith only[t8,w3,t4,t6,w9,m0,w7,t2,o8,un,uv,cm,hg,f1,j7,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[t8,w3,t4,t9,h.q.ha,w9,m0,w7,t2,av,cm,hg,j7,q3,q8,q2,q0]
      ·linarith only[t8,w3,t4,t6,w9,m0,w7,t2,um,cm,hg,f1,j7,q3,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[t8,w3,t4,t9,h.q.hv.1,h.q.ha,w9,m0,w7,t2,av,cm,hg,f1,j7,q3,q0]
      ·linarith only[t8,w3,t4,t6,w9,m0,w7,t2,um,cm,hg,f1,j7,q3,q8,q0]
  ·linarith only[t8,w3,t4,t9,t6,w9,m0,w7,t2,ut,uv,cm,gr,her,f1,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t7:=h.q.hc;have t9:=h.q.hi;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t7,t4,t9,t5,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[t7,t4,t9,h.q.hv.2,w9,m0,w7,t2,ut,uv,hg,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t4,t9,t5,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t4,t9,h.q.hv.2,w9,m0,w7,t2,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t4,t9,t5,h.q.ha,w9,m0,w7,t2,o8,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t7,t4,t9,h.q.hv.2,w9,m0,w7,t2,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases h.vCases with q3|⟨q3,q8,j5,j2,f7,y1⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[t7,t9,w7,t2,o8,re,uk,ue,hk,q6,wax0,wax1,wax2,q3,q1]
     ·rcases h.uCases with q2|⟨q2,q9,f3,j8,g6⟩
      ·linarith only[t7,t4,t5,w9,m0,w7,t2,o8,re,hs,q6,wax0,wax1,wax2,q1,q2]
      ·linarith only[t7,t4,t9,w7,t2,uk,ur,hk,q6,wax0,wax1,wax2,q3,q2,q9]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[t4,vr,q1]
     ·linarith only[t7,t4,t9,w9,m0,w7,t2,o8,hk,q6,wax0,wax1,wax2,q3,y1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t4,t9,h.q.ha,w9,m0,w7,t2,o8,un,av,ue,cm,hs,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t4,t9,w9,m0,w7,t2,ut,uv,cm,ie,hk,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q6,q2]
     ·linarith only[t4,t9,w9,m0,w7,t2,ut,uv,ue,hk,rv,xmu,q6,y,q1,q5,q9]
     ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
      ·rcases step53 w (0) with q4|q4
       ·linarith only[t9,w7,t2,o8,re,uk,ue,hk,xmu,y,q1,q5,q2,q9,q0,q4]
       ·rcases h.uCases with q7|⟨q7,f2,f8,g2,o0⟩
        ·linarith only[t4,t5,w9,m0,w7,t2,o8,re,hs,xmu,y,q1,q5,q2,q9,q4,q7]
        ·linarith only[t4,t9,w7,t2,uk,ur,hk,xmu,y,q1,q5,q2,q9,q0,q7,f2]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
       ·exfalso;linarith only[t4,vr,q4]
       ·linarith only[t4,t9,w9,m0,w7,t2,o8,hk,xmu,y,q1,q5,q2,q9,q0,f4,q4]
     ·linarith only[t4,t9,w9,m0,w7,t2,ut,uv,ue,cm,hk,rv,xmu,y,q1,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w1:=h.q.ha;have w3:=h.q.hX;have w7:=h.cz;have w9:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t5,t6,w1,w9,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t5,t6,w1,w9,h.so,hg,hw,high.eq,wax0]
   ·linarith only[t7,w3,t4,t5,w9,h.so,w7,t2,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t7,t8,w3,t4,t9,t5,w9,w7,t2,o8,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t7,t4,t9,t5,w9,w7,t2,o8,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
     ·exfalso;linarith only[t4,t5,t6,w1,w9,h.so,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[t5,w1,w9,h.so,hg,ie,high.eq,wax0,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q5,j4,j0,g3⟩
     ·rcases h.vCases with q2|⟨q2,q9,f3,j8,g6,g9⟩
      ·linarith only[t7,t8,t4,t9,w9,h.so,w7,t2,o8,q6,wax0,wax1,wax2,q3,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
       ·exfalso;linarith only[t4,hg,high.eq,wax0,q9,j8,q0]
       ·linarith only[t7,t8,t9,w7,o8,t1,ie,high.eq,q6,wax0,wax1,wax2,q1,q2,q9,q0]
     ·linarith only[t7,t8,t4,t9,w9,h.so,w7,t2,um,uv,hg,high.eq,wax0,wax1,wax2,q5,j4]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[t7,w3,t4,t6,w7,t1,uv,av,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q5]
    ·rcases step53 p (1653) with q1|q1
     ·linarith only[t7,w3,t5,t6,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,q8,j5,j2,q1]
     ·rcases h.vCases with q2|⟨q2,q9,f3,j8,g6,g9⟩
      ·rcases step53 k (426) with q0|q0
       ·linarith only[t7,w3,w1,w7,ut,lm,high.w2,q6,wax0,wax1,wax2,q3,j5,q1,q2,q0]
       ·linarith only[t7,w3,t4,w1,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,j5,j2,q2,q0]
      ·linarith only[t7,w3,t4,t9,w7,o8,high.eq,high.w2,q6,wax0,wax1,wax2,j2,q2,q9,g9]
    ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
     ·linarith only[t7,w3,t4,w1,w7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2,q1]
     ·exfalso;linarith only[t4,t9,high.w2,j5,q1,q5]
    ·linarith only[t7,w3,t5,t6,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
    ·linarith only[t7,w3,t4,t5,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t7,t8,w3,t4,t5,t6,w7,o8,t1,av,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[t7,t8,w3,t4,t5,t6,w7,o8,t1,av,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t4,t9,w9,w7,t2,o8,ut,av,lm,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t4,t9,w9,w7,t2,o8,ut,av,lm,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,w3,t4,t9,w9,w7,t2,o8,ut,av,lm,la,high.eq,high.w2,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x370
section ProofsLocalPay71PriceProofF12863x181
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
theorem pay71PriceProofF12863x181:Rules53 .f 256 ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t3:=h.q.he.1;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have w0:=h.q.hr;have w6:=h.limit;have w7:=h.cz;have w9:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t7,t3,h.q.hi,w0,w9,h.so,w7,t2,o8,un,ezr,kwz,l0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[t3,t5,t6,w9,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[t7,t8,t3,t6,w0,w9,w7,h.pay.floor,un,ezr,az,hz.hw,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩|⟨q1,q5,j4,j0⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[t7,t8,t3,t6,w0,w9,w7,ezr,erz,az,hz.hw,t0,y0,q3,q9]
    ·linarith only[t7,t8,t3,w0,w9,w7,w6,ut,ez,ezr,t0,y0,q3,q1,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[t7,t8,t3,t6,w9,w7,o8,un,ezr,hz.hw,t0,y0,j4,j0,q2]
     ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,t3,t6,w0,w9,w7,w6,o8,ut,ezr,t0,y0,q2,q9]
     ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j4,q2]
     ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q2]
     ·linarith only[t7,t8,t3,t5,t6,w9,w7,w6,o8,un,ezr,hz.hw,t0,y0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,o8,un,ezr,hz.hw,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,t3,w9,w7,w6,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,w6,o8,ut,ez,ezr,t0,y0,q0,j1]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,ut,ezr,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,w6,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,w6,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,o8,un,ez,ezr,t0,y0,j0,q9,q0]
      ·linarith only[t7,t8,t3,w9,w7,w6,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,w0,w9,w7,ut,ez,ezr,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,w0,w9,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,t3,w0,w9,w7,ut,ez,ezr,erz,t0,y0,q1,j0,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,o8,un,ez,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,t3,w9,w7,w6,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,w0,w9,w7,w6,ut,ez,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,w0,w9,w7,ut,ez,ezr,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,t3,w9,w7,w6,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,ut,ezr,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
    ·linarith only[t7,t8,t3,t5,w0,w9,w7,ut,ez,erz,t0,y0,q1,j4,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,ut,ezr,erz,t0,y0,q1,j0,q2,q0]
      ·linarith only[t7,t8,t3,t5,w0,w9,w7,w6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,w9,w7,w6,o8,un,ez,ezr,erz,t0,y0,j1]
      ·linarith only[t7,t8,t3,t5,w0,w9,w7,ut,ez,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w9,w7,w6,o8,un,ezr,erz,t0,y0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,o8,un,ezr,t0,y0,j0,q9,q0]
      ·linarith only[t7,t8,t3,t5,w9,w7,w6,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j0,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,t3,t5,t6,w9,w7,w6,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,o8,un,ezr,hz.hw,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,w0,w9,w7,w6,o8,ut,ez,ezr,t0,y0,q0,j1]
      ·linarith only[t7,t8,t3,t5,w0,w9,w7,ut,ez,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,w6,ut,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,o8,un,ezr,t0,y0,j0,q9,q0]
      ·linarith only[t7,t8,t3,w9,w7,w6,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,w6,ut,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
     ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j0,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,t3,t6,w9,w7,w6,ut,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,t8,t3,t6,w0,w9,w7,o8,un,ezr,t0,y0,j0,q2,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,j1]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,ut,erz,t0,y0,q1,j0,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
      ·linarith only[t7,t8,t3,t5,t6,w0,w9,w7,w6,ut,erz,t0,y0,q1,q0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.neg hz with q3|⟨q3,q8⟩
   ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
    ·linarith only[t7,t8,h.q.he.2,h.q.hK,w9,w7,t2,o8,uk,ez,tf,y0,q3,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     linarith only[t7,t8,h.q.hi,w9,w7,t2,o8,tf,y0,q3,q1,j0,g8,ve]
   ·rcases h.fix with q1|⟨q1,q5,j4⟩
    ·linarith only[t7,t8,h.q.hi,t5,w9,w7,t2,ut,ez,tf,y0,q3,q8,q1]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[t7,t8,h.q.he.2,w9,w7,t2,um,av,kwz,tf,y0,q3,q8,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pos;have t3:=h.q.he.1;have t8:=h.q.hL;have t9:=h.q.hi;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j7⟩|⟨f1,j7⟩
  ·rcases h.fix with q3|⟨q3,q8,j5⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[t8,t3,t9,h.q.ha,w9,m0,w7,t2,ut,cm,hg,ie,j7,q3,q1,q2]
     ·linarith only[t8,t9,w9,m0,w7,t2,ut,uv,cm,hg,ie,f1,j7,q3,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[t8,t3,t9,h.q.ha,w9,m0,w7,t2,ut,cm,hg,ie,f1,j7,q3,q2]
     ·linarith only[t8,t9,w9,m0,w7,t2,ut,uv,cm,hg,ie,f1,j7,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[t8,t3,t9,h.q.ha,w9,m0,w7,t2,av,cm,hg,j7,q3,q8,q2,q0]
      ·linarith only[t8,t3,w9,m0,w7,t2,um,cm,hg,ie,f1,j7,q3,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[t8,t3,t9,h.q.ha,w9,m0,w7,t2,av,cm,hg,f1,j7,q3,q8,q0]
      ·linarith only[t8,t3,w9,m0,w7,t2,um,cm,hg,ie,f1,j7,q3,q8,q0]
  ·linarith only[t8,t9,w9,m0,w7,t2,um,ut,uv,cm,hg,ie,gr,f1,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.pay.pos;have t3:=h.q.he.1;have t7:=h.q.hc;have t9:=h.q.hi;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w9,m0,w7,t2,o8,av,hg,ie,hk,hL,wax0,wax1,q3]
    ·linarith only[t7,t9,w9,m0,w7,t2,um,ut,uv,hg,ie,hk,hL,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w9,m0,w7,t2,o8,av,hg,ie,hk,wax0,wax1,wax3,q3]
    ·linarith only[t7,t9,w9,m0,w7,t2,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t7,t3,t9,h.q.ha,w9,m0,w7,t2,o8,av,hg,ie,hk,wax0,wax1,wax3,q3]
    ·rcases step53 k (42) with q1|q1
     ·linarith only[t7,h.q.hv.1,w9,w7,t2,um,ut,hg,ie,hk,hs,wax0,wax1,wax3,q3,q1]
     ·rcases h.fix with q2|⟨q2,q9,f3⟩
      ·linarith only[t7,t9,w9,m0,w7,t2,ut,uv,hg,ie,hk,wax0,wax1,wax3,q3,q2]
      ·rcases h.cash67 with q0|⟨q0,j1⟩
       ·exfalso;linarith only[q2,q0]
       ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
        ·linarith only[t7,t3,t9,w9,w7,um,av,hk,q6,wax0,wax1,wax3,q3,q1,q9,j1,q4]
        ·linarith only[t7,t3,w9,w7,t2,um,hg,ie,hk,wax0,wax1,wax3,q3,q1,q9,q4]
   ·linarith only[t7,t9,w9,w7,t2,o8,un,ur,ue,ie,hk,hs,q6,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t3,t9,h.q.ha,w9,m0,w7,t2,o8,av,ur,cm,ie,hs,lmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t3,t9,w9,m0,w7,t2,ut,uv,cm,ie,hk,lmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q6,q2]
     ·linarith only[t9,w9,w7,t2,o8,un,ur,ue,ie,hk,hs,q6,y,q1,q5,q9]
     ·linarith only[t9,w9,w7,t2,o8,un,ur,ue,ie,hk,hs,y,q1,q5,q2,q9]
     ·linarith only[t3,t9,w9,w7,t2,o8,ur,cm,ie,hk,hs,rv,y,q3,q1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.floor;have t2:=h.pay.pos;have t3:=h.q.he.1;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have t8:=h.q.hL;have t9:=h.q.hi;have w1:=h.q.ha;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t5,t6,w1,w9,m0,hg,hw,high.eq,wax0]
   ·linarith only[t7,t5,w9,m0,w7,t2,o8,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (114) with q1|q1
     ·exfalso;linarith only[t4,t5,t6,w1,w9,m0,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[t5,w1,w9,m0,hg,ie,high.eq,wax0,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q5,j4,j0,g3⟩
     ·rcases h.vCases with q2|⟨q2,q9,f3,j8,g6,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with q0|q0
       ·linarith only[t7,t8,t9,w9,m0,w7,t2,o8,q6,wax0,wax1,q3,q1,q2,q0]
       ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,o8,q6,wax0,wax1,q1,q2,q0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with q0|q0
       ·exfalso;linarith only[t4,hg,high.eq,wax0,q9,j8,q0]
       ·linarith only[t7,t8,t9,w9,w7,o8,t1,ie,high.eq,q6,wax0,wax1,q1,q2,q9,q0]
     ·rcases step53 k (141) with q2|q2
      ·rcases step53 e (0) with q0|q0
       ·exfalso;linarith only[t5,w9,m0,hg,ie,high.eq,wax0,j4,q2,q0]
       ·linarith only[t7,t8,w9,m0,w7,t2,um,uv,hg,high.eq,wax0,wax1,q5,j4,q2,q0]
      ·rcases h.fix with q0|⟨q0,j1,f5⟩
       ·exfalso;linarith only[q5,q0]
       ·rcases h.cash67 with q4|⟨q4,j9⟩
        ·exfalso;linarith only[q5,q4]
        ·linarith only[t7,t8,t3,t9,w9,w7,t2,um,high.eq,q6,wax0,wax1,j4,q2,j1,j9]
   ·linarith only[t7,t3,t9,w9,w7,t2,o8,un,av,hg,ie,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
    ·linarith only[t7,t8,t5,w1,w9,w7,t2,o8,av,hg,ie,la,high.eq,wax0,wax2,q3]
    ·rcases h.uCases with q1|⟨q1,q5,j4,j0,g3⟩
     ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,o8,ie,q6,wax0,wax2,q3,q1]
     ·linarith only[t7,t8,t3,t9,w9,m0,w7,t2,um,uv,hg,high.eq,wax0,wax2,q5,j4]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2⟩|⟨q3,q8,j5,j2,f7⟩|⟨q3,q8,j5,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[t7,t3,t5,w9,w7,t1,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q5]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q2|q2
      ·exfalso;linarith only[t5,t6,w1,hg,lm,high.eq,q8,q2]
      ·rcases h.vCases with q0|⟨q0,j1,f5,f6,g4,f4⟩
       ·rcases step53 p (798) with q4|q4
        ·exfalso;linarith only[t4,t5,t6,high.eq,q6,wax0,q8,j2,q1,q4]
        ·rcases step53 k (213) with q7|q7
         ·linarith only[t7,w9,w7,ut,high.eq,q6,wax0,wax1,wax2,q3,j5,q1,q2,q0,q4,q7]
         ·linarith only[t7,t6,w1,w9,w7,ut,high.eq,q6,wax1,wax2,q3,j2,q1,q2,q0,q7]
       ·exfalso;linarith only[t4,t6,hg,high.eq,high.w2,q1,q0,j1]
     ·linarith only[t7,t3,t9,w9,w7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q8,j2,q1]
    ·rcases h.vCases with q1|⟨q1,q5,j4,j0,g3,g8⟩
     ·rcases step53 i (0) with q2|q2
      ·rcases step53 k (213) with q0|q0
       ·exfalso;linarith only[lm,high.eq,q6,wax0,q8,q1,q2,q0]
       ·linarith only[t7,t9,w1,w9,w7,ut,hg,high.eq,wax0,wax1,wax2,q3,j5,j2,q1,q0]
      ·exfalso;linarith only[t4,q8,q1,q2]
     ·exfalso;linarith only[t4,t9,high.w2,j5,q1,q5]
    ·linarith only[t7,t3,t5,w9,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
    ·linarith only[t7,t3,t5,w9,w7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q8,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t7,t8,t3,t5,w9,w7,t1,ut,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[t7,t8,t3,t5,w9,w7,t1,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,t3,t9,t5,w1,w9,w7,t2,o8,av,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,t3,t9,t5,w1,w9,w7,t2,o8,av,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t8,t3,t9,t5,w1,w9,w7,t2,o8,av,la,high.eq,high.w2,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x181
