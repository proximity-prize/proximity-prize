import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofA6463x179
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
theorem pay72PriceProofA6463x179:Rules53 .a 128 ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w0:=h.q.hX;have w3:=h.limit;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,y1⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t5,t7,w7,w8,w4,t0,o7,un,ue,ezr,erz,q1,q2,j0,f8]
  ·linarith only[t5,t7,w7,w8,t0,o7,un,ue,ezr,erz,q1,q2,j0,f8,y1]
  ·rcases h.fix with q0|⟨q0,j5,j8⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·exfalso;linarith only[t1,t3,t4,w7,w8,az,hz.hw,q1,q4]
    ·exfalso;linarith only[q0,q4]
    ·rcases h.zeros60 with ⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩
     ·exfalso;linarith only[q0,q7]
     ·linarith only[t5,t6,w0,t3,t4,w4,w3,o7,ut,ez,ezr,q1,q2,q4,q9]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[q9,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j9,j3,q3]
      ·rcases step53 r (21) with q6|q6
       ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
        ·linarith only[t5,t6,w0,t1,t3,t4,w4,w3,ut,erz,q1,q2,q0,q3,q5]
        ·exfalso;linarith only[t1,q6,q5]
       ·linarith only[t5,t6,w0,t1,t3,w4,o9,ut,ez,erz,q1,q2,q0,q3,q6]
      ·linarith only[t5,t6,w0,t1,w4,w3,o7,un,ezr,erz,hz.hw,q1,q2,q3,j4]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j9,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[q9,q3]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q3,q6]
       ·linarith only[t5,t6,w0,t1,t3,w4,w3,ut,ez,erz,q1,q2,q0,j3,q6]
       ·linarith only[t5,t6,w0,t1,w4,w3,o7,un,ezr,erz,hz.hw,q1,q2,q6,f2]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,ez,erz,q1,q2,q0,j3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t1,t8,w4,o7,un,ezr,hz.hw,q1,q2,q3,j4,q6]
       ·linarith only[t5,t6,w0,t1,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q6]
       ·linarith only[t5,t6,w0,t1,t4,w4,w3,o7,ut,ezr,erz,hz.hw,q1,q2,f2]
       ·linarith only[t5,t6,w0,t1,t4,w4,o7,un,ezr,erz,hz.hw,q1,q2,q3,q6]
       ·linarith only[t5,t6,w0,t1,t4,w4,w3,o7,ut,ezr,erz,hz.hw,q1,q2,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q6]
      ·linarith only[t5,t6,w0,t1,t4,w4,o7,un,ezr,erz,hz.hw,q1,q2,j3,q3]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t1,t8,w4,ut,ezr,erz,q1,q2,q0,j3,q3,q6]
       ·linarith only[t5,t6,w0,t1,t3,w4,w3,ut,ez,erz,q1,q2,q0,j3,q6]
       ·linarith only[t5,t6,w0,t1,t4,w4,w3,o7,ut,ezr,erz,hz.hw,q1,q2,f2]
       ·linarith only[t5,t6,w0,t1,t4,w4,o7,un,ezr,erz,hz.hw,q1,q2,j3,q6]
       ·linarith only[t5,t6,w0,t1,t4,w4,w3,o7,ut,ezr,erz,hz.hw,q1,q2,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q6]
      ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q3]
     ·linarith only[t5,t6,w0,t3,w4,ut,ez,ezr,erz,hz.hw,q1,q2,q0,j9,j3]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,w4,w3,ut,erz,q1,q2,q0,j3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,re,ut,hz.hw,q1,q2,q0,q3,q5,f3]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t8,w4,ut,erz,hz.hw,q1,q2,q0,q3,q6,f2,q5]
        ·linarith only[t5,t6,w0,t4,w4,w3,ut,erz,hz.hw,q1,q2,q0,q3,q6,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,q1,q2,q0,q3,q5,f3]
        ·linarith only[t5,t6,w0,t8,w4,ut,ez,erz,hz.hw,q1,q2,q0,j3,q3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q5]
       ·linarith only[t5,t6,w0,t8,w4,ut,ez,erz,hz.hw,q1,q2,q0,j3,q3,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t8,w4,ut,erz,q1,q2,q0,j3,q3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,w4,w3,ut,erz,q1,q2,q0,q6,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,f3]
        ·linarith only[t5,t6,w0,t8,w4,ut,ez,erz,hz.hw,q1,q2,q0,j3,q3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q5]
       ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t7,w4,o7,q1,q2,j3,q3,j4,f6,ve,vr,q6]
       ·linarith only[t5,t6,w0,t7,w4,o7,q1,q2,j3,q3,j4,f6,ve,vr,f2]
       ·linarith only[t5,t6,w0,t7,w4,o7,q1,q2,j3,q3,j4,f6,ve,vr,q6]
       ·linarith only[t5,t6,w0,t7,w4,o7,q1,q2,j3,q3,j4,f6,ve,vr,q6]
       ·linarith only[t5,t6,w0,t7,w4,o7,q1,q2,j3,q3,j4,f6,ve,vr,q6]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,w4,w3,ut,erz,q1,q2,q0,j3,q5]
        ·linarith only[t5,t6,w0,t4,t8,w4,w3,ut,erz,q1,q2,q0,q3,q5,f3]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t8,w4,ut,erz,hz.hw,q1,q2,q0,j3,q3,f2,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,w4,w3,ut,erz,q1,q2,q0,q6,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,q1,q2,q0,q3,q5,f3]
        ·linarith only[t5,t6,w0,t8,w4,ut,ez,erz,hz.hw,q1,q2,q0,j3,q3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q5]
       ·linarith only[t5,t6,w0,t8,w4,ut,ez,erz,hz.hw,q1,q2,q0,j3,q3,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t8,w4,re,ut,erz,q1,q2,q0,j3,q3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,w4,w3,ut,erz,q1,q2,q0,q6,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,f3]
        ·linarith only[t5,t6,w0,t8,w4,ut,ez,erz,hz.hw,q1,q2,q0,j3,q3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q5]
        ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q5]
       ·linarith only[t5,t6,w0,t8,w4,w3,ut,ez,erz,hz.hw,q1,q2,q0,q3,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[t5,t6,w0,w7,h.bi,w4,o7,q1,q2,q4,j3,q3,j4,f6,ve,vr]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·linarith only[t5,t6,w0,t1,t3,t4,t8,h.q.ha,w4,o9,ezr,erz,q1,q2,j1]
  ·rcases h.fix with q0|⟨q0,j5,j8⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·exfalso;linarith only[t1,t3,t4,w7,w8,az,hz.hw,q1,q4]
    ·exfalso;linarith only[q0,q4]
    ·linarith only[t5,t6,w0,t1,t3,t4,h.q.ha,ut,erz,az,q1,q2,j0,q0,q4]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·linarith only[t5,t6,w0,t1,t3,t4,t8,h.q.ha,o9,ezr,erz,q1,q2,j0,j1]
  ·linarith only[t5,t6,w0,t1,t3,t4,t8,h.q.ha,w4,o9,rb,ezr,erz,q1,q2]
  ·rcases h.vCases with q0|⟨q0,j5,j8,j6,f9,g6⟩
   ·rcases h.fix with q4|⟨q4,j1,f4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q7|q7
     ·exfalso;linarith only[t3,ez,kwz,q1,q7]
     ·rcases h.zeros60 with ⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩
      ·exfalso;linarith only[q4,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 w (0) with q5|q5
        ·linarith only[t5,t6,t7,h.q.hK,w4,t0,ut,q1,q2,j0,q0,q4,q7,q5]
        ·linarith only[t5,t6,t3,w7,w8,w4,t0,ut,ay,q1,q2,j0,q4,q7,j4,q6,q5]
       ·rcases step53 w (0) with q5|q5
        ·linarith only[t5,t6,t7,h.q.hK,w4,t0,ut,q1,q2,j0,q0,q4,q7,q5]
        ·linarith only[t5,t6,t2,t3,w7,w8,w4,t0,ut,ez,q1,q2,j0,q4,q5]
      ·linarith only[t5,t6,t2,t3,w7,w8,w4,o9,ut,ez,q1,q2,j0,q4,j4,f0]
      ·linarith only[t5,t6,t2,t7,w7,w8,w4,ut,q1,q2,j0,q0,q4,j4,f0,f1]
      ·linarith only[t5,t6,t2,t3,w7,w8,w4,o9,ut,ez,q1,q2,j0,q4,j4,f0]
      ·linarith only[t5,t6,t2,w7,w8,w4,ut,ez,q1,q2,j0,q0,q4,j4,f0,f1]
      ·linarith only[t5,t6,t2,t3,w7,w8,w4,ut,ez,q1,q2,j0,q4,j4,f0,f1]
    ·rcases h.cash67 with q7|⟨q7,q9⟩
     ·exfalso;linarith only[q4,q7]
     ·rcases h.uCases with q3|⟨q3,j4,f0,f1,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
       ·exfalso;linarith only[t3,ez,kwz,q1,q6]
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·exfalso;linarith only[q4,q3,q5]
        ·linarith only[t5,t6,t2,t7,w7,w8,w4,t0,q1,q2,j0,q0,q3,q6,q5]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
       ·exfalso;linarith only[t3,ez,kwz,q1,q6]
       ·rcases step53 T (10) with q5|q5
        ·rcases step53 r (33) with j2|j2
         ·linarith only[t5,t6,t2,t7,w4,uk,q1,q2,j0,q0,q9,q3,f0,q5,j2]
         ·linarith only[t5,t6,t2,t7,w4,t0,uk,q1,q2,j0,q0,q9,q3,f0,j2]
        ·rcases splitGap53 h.modT (by decide) (2) with j2|j2
         ·exfalso;linarith only[um,q5,j2]
         ·linarith only[t5,t6,t2,t7,w4,t0,um,uk,q2,j0,q0,q6,j2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q4|⟨q4,j1⟩
    ·linarith only[t5,t6,t7,w4,t0,o7,q1,q2,j0,q0,j6,g6,ve,q4]
    ·linarith only[t5,t6,t7,w4,t0,o7,kz,q1,q2,j0,q0,g6,ve,j1]
  ·rcases h.vCases with q0|⟨q0,j5,j8,j6,f9,g6⟩
   ·rcases h.fix with q4|⟨q4,j1,f4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q7|q7
     ·exfalso;linarith only[t3,ez,kwz,q1,q7]
     ·rcases h.zeros60 with ⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩
      ·exfalso;linarith only[q4,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 w (0) with q5|q5
        ·linarith only[t5,t6,w0,t7,h.q.hK,t0,ut,q1,q2,j0,q0,q4,q7,q5]
        ·linarith only[t5,t6,w0,t3,w7,w8,t0,ut,ay,q1,q2,j0,q4,q7,j4,q6,q5]
       ·rcases step53 w (0) with q5|q5
        ·linarith only[t5,t6,w0,t7,h.q.hK,t0,ut,q1,q2,j0,q0,q4,q7,q5]
        ·linarith only[t5,t6,w0,t2,t3,w7,w8,t0,ut,ez,q1,q2,j0,q4,q5]
      ·linarith only[t5,t6,w0,t2,t3,w7,w8,o9,ut,ez,q1,q2,j0,q4,j4,f0]
      ·linarith only[t5,t6,w0,t2,t7,w7,w8,ut,q1,q2,j0,q0,q4,j4,f0,f1]
      ·linarith only[t5,t6,w0,t2,t3,w7,w8,o9,ut,ez,q1,q2,j0,q4,j4,f0]
      ·linarith only[t5,t6,w0,t2,w7,w8,ut,ez,q1,q2,j0,q0,q4,j4,f0,f1]
      ·linarith only[t5,t6,w0,t2,t3,w7,w8,ut,ez,q1,q2,j0,q4,j4,f0,f1]
    ·rcases h.cash67 with q7|⟨q7,q9⟩
     ·exfalso;linarith only[q4,q7]
     ·rcases h.uCases with q3|⟨q3,j4,f0,f1,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
       ·exfalso;linarith only[t3,ez,kwz,q1,q6]
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·exfalso;linarith only[q4,q3,q5]
        ·linarith only[t5,t6,w0,t2,t7,w7,w8,t0,q1,q2,j0,q0,q3,q6,q5]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
       ·exfalso;linarith only[t3,ez,kwz,q1,q6]
       ·rcases step53 T (10) with q5|q5
        ·rcases step53 r (33) with j2|j2
         ·linarith only[t5,t6,w0,t2,t7,uk,q1,q2,j0,q0,q9,q3,f0,q5,j2]
         ·linarith only[t5,t6,w0,t2,t7,t0,uk,q1,q2,j0,q0,q9,q3,f0,j2]
        ·rcases splitGap53 h.modT (by decide) (2) with j2|j2
         ·exfalso;linarith only[um,q5,j2]
         ·linarith only[t5,t6,w0,t2,t7,t0,um,uk,q2,j0,q0,q6,j2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q4|⟨q4,j1⟩
    ·linarith only[t5,t6,w0,t7,t0,o7,q1,q2,j0,q0,j6,g6,ve,q4]
    ·linarith only[t5,t6,w0,t7,t0,o7,kz,q1,q2,j0,q0,g6,ve,j1]
  ·linarith only[t5,t6,w0,t7,w4,t0,ut,uv,uk,ez,kz,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[t6,w0,t7,h.q.hK,h.cz,t0,o7,un,uv,cm,hg,ie,q2,q0]
   ·linarith only[t6,w0,h.q.he.1,t7,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t0,o7,av,cm,hg,q1,q2,q0]
  ·rcases hf with q0|q0
   ·linarith only[t6,w0,t7,h.b0,h.so,h.cz,t0,o7,ut,uv,cm,hg,ie,q1,j0,q0]
   ·linarith only[t6,w0,h.q.he.1,t7,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t0,o7,av,cm,hg,q2,j0,q0]
  ·linarith only[w0,t7,h.b0,h.so,h.cz,t0,ut,uv,cm,hg,ie,gr,her,q1,q2,j0]
  ·linarith only[t6,w0,h.q.he.2,t7,h.cz,o7,h.pay.floor,uv,av,cm,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t1:=h.q.he.1;have t3:=h.q.hv.1;have t5:=h.q.hc;have t7:=h.q.hi;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t5,t1,t7,t3,h.q.ha,w7,w8,w4,t0,o7,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t5,t7,w7,w8,w4,t0,o7,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t1,t7,t3,h.q.ha,w7,w8,w4,t0,o7,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t7,w7,w8,w4,t0,o7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t1,t7,t3,h.q.ha,w7,w8,w4,t0,o7,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t7,w7,w8,w4,t0,o7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t5,t1,t7,w7,w8,w4,t0,o7,un,ur,hk,rv,q8,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t1,t7,t3,h.q.ha,w7,w8,w4,t0,o7,av,cm,hk,hX,lmu,xmu,q8,y,q0]
   ·rcases nearDiv53 nuq with q4|⟨q4,j1⟩
    ·linarith only[t7,w7,w8,w4,t0,o7,ut,uv,cm,ie,hk,lmu,xmu,q8,y,q0,q4]
    ·rcases h.bucket hg with q7|⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9⟩
     ·exfalso;linarith only[q8,q7]
     ·linarith only[t1,t7,w7,w8,w4,t0,o7,un,ur,hk,rv,xmu,q8,y,q4,j1,q9]
     ·linarith only[t1,t7,w7,w8,w4,t0,o7,un,ur,hk,rv,xmu,y,q4,j1,q7,q9]
     ·linarith only[t7,w7,w8,w4,t0,o7,ut,ur,cm,ie,hk,rv,xmu,y,q0,q4,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t9:=h.q.ha;have w0:=h.q.hX;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f5⟩|⟨q8,f5⟩|⟨q8,f5⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t3,t4,t9,w7,w8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t3,t4,t9,w7,w8,hg,hw,high.eq,wax0]
   ·linarith only[t5,w0,t3,t9,w7,w8,w4,t0,o7,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t5,t6,w0,t1,t7,t3,t9,w7,w8,w4,t0,o7,av,hg,high.eq,wax0,wax1]
   ·linarith only[t5,t1,t7,t3,t9,w7,w8,w4,t0,o7,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[t5,t6,t3,w7,w4,t0,o7,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases h.uCases with q7|⟨q7,q9,j9,j3,g9⟩
      ·rcases step53 a (0) with q3|q3
       ·linarith only[t5,t6,t1,t7,w4,t0,o7,high.eq,q8,wax0,wax1,wax2,q0,q4,q7,q3]
       ·rcases step53 k (83) with q6|q6
        ·linarith only[t5,t6,t3,w7,w8,w4,t0,o7,ie,q8,wax0,wax1,wax2,q0,q7,q6]
        ·linarith only[t5,t6,t1,t7,w4,t0,o7,hg,high.eq,wax0,wax1,wax2,q4,q7,q3,q6]
      ·linarith only[t5,t6,t1,t7,w7,w8,w4,t0,um,hg,high.eq,wax0,wax1,wax2,q4,q9,j9]
     ·linarith only[t5,t6,t7,w7,w8,w4,t0,o7,hg,ie,high.eq,wax0,wax1,wax2,q4,j1,g5]
   ·rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6,f9⟩|⟨q0,j5,j8,j6,f9⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t5,w0,t1,t7,w4,o9,av,ie,lm,high.eq,high.w2,q8,wax0,wax1,wax2,j1]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
     ·rcases step53 p (373) with q7|q7
      ·exfalso;linarith only[t2,t3,t4,high.eq,q8,wax0,j5,j6,q4,q7]
      ·linarith only[t5,w0,t2,t9,w4,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,q0,q4,q7]
     ·linarith only[t5,w0,t7,w4,ut,ie,high.eq,q8,wax0,wax1,wax2,q0,j5,j8,j6,q4]
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·linarith only[t5,w0,t2,w4,ut,lm,high.eq,high.w5,q8,wax0,wax1,wax2,q0,j5,j6,q4]
     ·exfalso;linarith only[t2,t7,high.w2,j8,q4,j1]
    ·linarith only[t5,w0,t1,t3,w4,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
    ·linarith only[t5,w0,t1,t3,w4,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t5,t6,w0,t4,t9,w4,o7,o9,av,ie,lm,high.eq,high.w2,q8,wax0,wax1]
    ·linarith only[t5,t6,w0,t4,t9,w4,o7,o9,av,ie,lm,high.eq,high.w2,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t1,t7,w7,w8,w4,t0,o7,un,av,lm,high.eq,high.w2,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t1,t7,w7,w8,w4,t0,o7,un,av,lm,high.eq,high.w2,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t1,t7,t3,t9,w7,w8,w4,t0,o7,av,high.eq,high.w2,q8,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x179
section ProofsLocalPay72PriceProofA6463x151tr1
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
theorem pay72PriceProofA6463x151tr1:Rules53 .a 64 ⟨40000003000,40000003000,-15855522915,14347713530,19809077317,-34156790447,-2374622203,0,4802022459,120,738121671,1595821358,-17522399556,2744012844,1293585501,1829341889,457335472⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w0:=h.q.hX;have w3:=h.limit;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,y1⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t5,t7,t3,h.q.hs,w4,t0,o7,un,ue,erz,q1,q2,j0,f8]
  ·linarith only[t5,t7,t3,h.q.hs,t0,o7,un,ue,erz,q1,q2,j0,f8,y1]
  ·rcases h.fix with q0|⟨q0,j5,j8⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith only[t5,t6,w0,t1,t3,t4,w4,t0,ut,erz,az,q1,q2,q0,q4]
    ·exfalso;linarith only[q0,q4]
    ·rcases h.zeros60 with ⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩
     ·exfalso;linarith only[q0,q7]
     ·linarith only[t5,t6,w0,t2,t3,w4,w3,o7,un,ez,ezr,q1,q2,q4,q9]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[q9,q3]
      ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,j3,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q3]
      ·linarith only[t5,t6,w0,t3,t8,w4,w3,re,ut,erz,q1,q2,q0,q3,j4]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j9,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q3]
     ·rcases h.zero66 with q3|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[q9,q3]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,f3]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j9,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,f2,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t3,t8,w4,w3,ut,erz,q1,q2,q0,q3,q5,f3]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j9,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
       ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,j3,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t3,t8,w4,w3,ut,erz,q1,q2,q0,q3,q5,f3]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j9,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t3,t8,w4,w3,ut,erz,q1,q2,q0,q3,q5,f3]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j9,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t7,t3,w4,o7,un,ezr,erz,q1,q2,j3,q3,q6]
       ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,q3,f2]
       ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,j3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j9,q3,q6]
     ·linarith only[t5,t6,w0,t3,t8,w4,re,ut,ez,erz,q1,q2,q0,j9,j3]
     ·rcases h.neg hz with q3|⟨q3,j4⟩
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,f3]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,f2,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,f3]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,f3]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,f3]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q5]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t7,t3,t8,w4,w3,o7,un,ezr,q1,q2,q3,q6]
       ·linarith only[t5,t6,w0,t1,t8,w4,w3,o7,un,ue,ezr,q1,q2,q3,f2]
       ·linarith only[t5,t6,w0,t7,t8,h.q.ha,w4,o7,un,ue,ezr,q1,q2,q3,q6]
       ·linarith only[t5,t6,w0,t1,t8,w4,w3,o7,un,ue,ezr,q1,q2,q3,q6]
       ·linarith only[t5,t6,w0,t7,t8,w4,w3,o7,un,ue,ezr,q1,q2,q3,q6]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[q9,q3]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,q3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,f2]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,ez,erz,q1,q2,q0,j3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t1,t7,t3,t8,w4,ut,erz,q1,q2,q0,j4,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,f2]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q6]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q3]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,f2]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,ut,erz,q1,q2,q0,j3,q3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t8,w4,w3,ut,ez,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,f2]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,ut,erz,q1,q2,q0,j3,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q6]
       ·linarith only[t5,t6,w0,t1,t3,t4,t8,w4,w3,ut,erz,q1,q2,q0,q6]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·linarith only[t5,t6,w0,t1,t3,t8,h.q.ha,w4,o9,av,ur,erz,q1,q2,j1]
  ·rcases h.fix with q0|⟨q0,j5,j8⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith only[t5,t6,w0,t1,t3,t4,t0,ut,erz,az,q1,q2,j0,q0,q4]
    ·exfalso;linarith only[q0,q4]
    ·linarith only[t5,t6,w0,t3,t4,t8,h.q.ha,ut,ez,erz,q1,q2,j0,q0,q4]
   ·linarith only[t5,t6,w0,t1,t3,t4,t8,h.q.ha,o9,ezr,erz,q1,q2,j0,j8]
  ·linarith only[t5,t6,w0,t1,t3,t8,w4,o9,av,rb,ez,ezr,erz,q1,q2]
  ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exfalso;linarith only[t3,ez,kwz,q1,q0]
   ·rcases h.uCases with q4|⟨q4,j1,f4,j7,g2⟩
    ·rcases h.zeros60 with ⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·exfalso;linarith only[q4,q7,q3]
      ·rcases step53 w (0) with q6|q6
       ·linarith only[t5,t6,t7,w7,w8,w4,t0,ez,q1,q2,j0,q0,q4,q3,q6]
       ·linarith only[t5,t6,t2,t3,w7,w8,w4,t0,ez,q1,q2,j0,q4,q3,q6]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·rcases h.vCases with q6|⟨q6,f2,g7,y0,y8,y4⟩
       ·rcases step53 r (16) with q5|q5
        ·linarith only[t5,t6,t7,h.q.hK,w4,t0,o7,q1,q2,j0,q0,q4,q6,q5]
        ·linarith only[t5,t6,t2,t7,w4,t0,o7,ay,q1,q2,j0,q4,q9,q3,q6,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[t5,t6,t7,w4,t0,o7,kz,q1,q2,j0,q0,q4,q6,ve]
      ·rcases step53 w (0) with q6|q6
       ·rcases h.vCases with q5|⟨q5,f3,y5,y9,y6,o1⟩
        ·linarith only[t5,t6,t7,h.q.hK,w4,t0,o7,q1,q2,j0,q0,q4,q6,q5]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
         exfalso;linarith only[ya,q3,f3]
       ·linarith only[t5,t6,t2,t3,w7,w8,w4,t0,o7,ez,q1,q2,j0,q4,q6]
     ·linarith only[t5,t6,t2,t7,t3,w7,w8,w4,t0,o7,q1,q2,j0,q4,q9,j9]
     ·linarith only[t5,t6,t2,t7,t3,w7,w8,w4,o7,q1,q2,j0,q4,q9,j9,j3]
     ·linarith only[t5,t6,t2,t7,t3,w7,w8,w4,t0,o7,q1,q2,j0,q4,q9,j9]
     ·linarith only[t5,t6,t2,t7,t3,w7,w8,w4,o7,q1,q2,j0,q4,q9,j9,j3]
     ·linarith only[t5,t6,t2,t3,w7,w8,w4,o7,ez,q1,q2,j0,q4,q9,j9,j3]
    ·rcases h.fix with q7|⟨q7,q9,j9⟩
     ·exfalso;linarith only[j1,q7]
     ·rcases h.cash67 with q3|⟨q3,j4⟩
      ·exfalso;linarith only[j1,q3]
      ·rcases step53 T (10) with q6|q6
       ·linarith only[t5,t6,t2,t7,w4,uk,q1,q2,j0,q0,q4,f4,q9,j4,q6]
       ·linarith only[t5,t6,t2,t7,w4,t0,um,uk,q1,q2,j0,q0,q9,q6]
  ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exfalso;linarith only[t3,ez,kwz,q1,q0]
   ·rcases h.uCases with q4|⟨q4,j1,f4,j7,g2⟩
    ·rcases h.zeros60 with ⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·exfalso;linarith only[q4,q7,q3]
      ·rcases step53 w (0) with q6|q6
       ·linarith only[t5,t6,w0,t7,w7,w8,t0,ez,q1,q2,j0,q0,q4,q3,q6]
       ·linarith only[t5,t6,w0,t2,t3,w7,w8,t0,ez,q1,q2,j0,q4,q3,q6]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·rcases h.vCases with q6|⟨q6,f2,g7,y0,y8,y4⟩
       ·rcases step53 r (16) with q5|q5
        ·linarith only[t5,t6,w0,t7,h.q.hK,t0,o7,q1,q2,j0,q0,q4,q6,q5]
        ·linarith only[t5,t6,w0,t2,t7,t0,o7,ay,q1,q2,j0,q4,q9,q3,q6,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[t5,t6,w0,t7,t0,o7,kz,q1,q2,j0,q0,q4,q6,ve]
      ·rcases step53 w (0) with q6|q6
       ·rcases h.vCases with q5|⟨q5,f3,y5,y9,y6,o1⟩
        ·linarith only[t5,t6,w0,t7,h.q.hK,t0,o7,q1,q2,j0,q0,q4,q6,q5]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
         exfalso;linarith only[ya,q3,f3]
       ·linarith only[t5,t6,w0,t2,t3,w7,w8,t0,o7,ez,q1,q2,j0,q4,q6]
     ·linarith only[t5,t6,w0,t2,t7,t3,w7,w8,t0,o7,q1,q2,j0,q4,q9,j9]
     ·linarith only[t5,t6,w0,t2,t7,t3,w7,w8,o7,q1,q2,j0,q4,q9,j9,j3]
     ·linarith only[t5,t6,w0,t2,t7,t3,w7,w8,t0,o7,q1,q2,j0,q4,q9,j9]
     ·linarith only[t5,t6,w0,t2,t7,t3,w7,w8,o7,q1,q2,j0,q4,q9,j9,j3]
     ·linarith only[t5,t6,w0,t2,t3,w7,w8,o7,ez,q1,q2,j0,q4,q9,j9,j3]
    ·rcases h.fix with q7|⟨q7,q9,j9⟩
     ·exfalso;linarith only[j1,q7]
     ·rcases h.cash67 with q3|⟨q3,j4⟩
      ·exfalso;linarith only[j1,q3]
      ·rcases step53 T (10) with q6|q6
       ·linarith only[t5,t6,w0,t2,t7,uk,q1,q2,j0,q0,q4,f4,q9,j4,q6]
       ·linarith only[t5,t6,w0,t2,t7,t0,um,uk,q1,q2,j0,q0,q9,q6]
  ·linarith only[t5,t6,w0,t2,t7,w4,t0,o7,ut,uk,ez,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[t6,w0,t2,t7,h.b0,h.so,h.cz,t0,ut,uv,uk,cm,hg,ie,q2,q0]
   ·linarith only[t6,w0,t2,t7,t3,h.q.ha,h.b0,h.so,h.cz,t0,h.pay.pole.1,av,cm,hg,q1,q2,q0]
  ·rcases hf with q0|q0
   ·linarith only[t6,w0,t2,t7,t3,h.b0,h.so,h.cz,t0,um,ut,cm,hg,q1,j0,q0]
   ·linarith only[t6,w0,t2,t7,t3,h.q.ha,h.b0,h.so,h.cz,t0,h.pay.pole.1,av,cm,hg,q2,j0,q0]
  ·linarith only[w0,t2,t7,t3,h.b0,h.cz,t0,um,ut,cm,ef,gr,her,q1,q2,j0]
  ·linarith only[t6,w0,t2,t7,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t5:=h.q.hc;have t7:=h.q.hi;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,t3,h.q.ha,w7,w8,w4,t0,o7,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t5,t2,t7,t3,w7,w8,w4,t0,um,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,t3,h.q.ha,w7,w8,w4,t0,o7,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t2,t7,t3,w7,w8,w4,t0,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,t3,h.q.ha,w7,w8,w4,t0,o7,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t2,t7,t3,w7,w8,w4,t0,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases step53 w (0) with q0|q0
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·linarith only[t5,t7,w4,t0,o7,h.oddLimit,re,ue,yn,hk,q8,wax0,wax1,wax2,q0,q4]
     ·have vr:=hv q4
      linarith only[t5,t2,t7,w4,t0,o7,hk,q8,wax0,wax1,wax2,q0,q4,g5,vr]
    ·rcases h.uCases with q4|⟨q4,j1,f4,j7,g2⟩
     ·rcases step53 i (0) with q7|q7
      ·linarith only[t5,t2,t3,w7,w8,w4,t0,o7,hk,q8,wax0,wax1,wax2,q0,q4,q7]
      ·linarith only[t5,t2,t3,w7,w8,w4,t0,o7,re,hk,q8,wax0,wax1,wax2,q4,q7]
     ·linarith only[t5,t2,t7,w4,t0,uv,uk,ur,hk,q8,wax0,wax1,wax2,q4,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t2,t7,t3,h.q.ha,w7,w8,w4,t0,o7,av,cm,hk,hL,lmu,xmu,q8,y,q0]
   ·rcases nearDiv53 nuq with q4|⟨q4,j1⟩
    ·linarith only[t2,t7,t3,w7,w8,w4,t0,um,ut,cm,hk,lmu,xmu,q8,y,q0,q4]
    ·rcases h.bucket hg with q7|⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9⟩
     ·exfalso;linarith only[q8,q7]
     ·linarith only[t2,t7,t3,w7,w8,w4,t0,o7,un,ue,hk,xmu,q8,y,q4,j1,q9]
     ·rcases step53 w (0) with q3|q3
      ·rcases h.vCases with q6|⟨q6,f2,g7,y0,y8,y4⟩
       ·linarith only[t7,w4,t0,o7,h.oddLimit,re,ue,yn,hk,xmu,y,q4,j1,q7,q9,q3,q6]
       ·have vr:=hv q6
        linarith only[t2,t7,w4,t0,o7,hk,xmu,y,q4,j1,q7,q9,q3,q6,y4,vr]
      ·rcases h.uCases with q6|⟨q6,f2,g7,y0,y8⟩
       ·rcases step53 i (0) with q5|q5
        ·linarith only[t2,t3,w7,w8,w4,t0,o7,hk,xmu,y,q4,j1,q7,q9,q3,q6,q5]
        ·linarith only[t2,t3,w7,w8,w4,t0,o7,re,hk,xmu,y,q4,j1,q7,q9,q6,q5]
       ·linarith only[t2,t7,w4,t0,uv,uk,ur,hk,xmu,y,q4,j1,q7,q9,q6,f2]
     ·linarith only[t2,t7,t3,w7,w8,w4,t0,o7,un,ue,cm,hk,xmu,y,q4,j1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t9:=h.q.ha;have w0:=h.q.hX;have w4:=h.cz;have w7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f5⟩|⟨q8,f5⟩|⟨q8,f5⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t3,t4,t9,w7,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t3,t4,t9,w7,h.so,hg,hw,high.eq,wax0]
   ·linarith only[t5,w0,t2,t3,w7,h.so,w4,t0,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t5,t6,w0,t2,t7,t3,w7,h.so,w4,t0,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t5,t2,t7,t3,w7,h.so,w4,t0,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with q0|⟨q0,j5,j8,j6,f9⟩
    ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
     ·exfalso;linarith only[t2,t3,t4,t9,w7,h.so,hg,high.eq,wax0,q4]
     ·linarith only[t5,t6,t2,t3,t9,w7,w4,t0,o7,hg,la,high.eq,wax0,wax1,wax2,q0,q4]
    ·linarith only[t5,t6,t2,t7,t3,w7,h.so,w4,t0,um,hg,high.eq,wax0,wax1,wax2,j5,j8]
   ·rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6,f9⟩|⟨q0,j5,j8,j6,f9⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t5,w0,t2,t7,w4,o9,un,av,lm,high.eq,high.w2,q8,wax0,wax1,wax2,j1]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
     ·exfalso;linarith only[t2,t3,t4,t9,hg,lm,q4]
     ·rcases h.vCases with q7|⟨q7,q9,j9,j3,g9,y2⟩
      ·rcases step53 a (0) with q3|q3
       ·rcases step53 k (53) with q6|q6
        ·rcases step53 r (42) with q5|q5
         ·exfalso;linarith only[t9,hg,high.eq,j5,q4,q5]
         ·exfalso;linarith only[high.eq,q8,wax0,q3,q6,q5]
        ·linarith only[t5,w0,t2,t7,t9,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j6,q7,q6]
       ·rcases step53 p (158) with q6|q6
        ·linarith only[t5,w0,t2,t3,t4,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j5,j6,q6]
        ·rcases step53 i (0) with q5|q5
         ·linarith only[t5,w0,t3,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j5,j8,j6,q3,q5]
         ·linarith only[t5,w0,t2,w4,ut,q8,wax0,wax1,wax2,q0,j5,q4,q7,q3,q6,q5]
      ·linarith only[t5,w0,t2,t7,w4,o7,high.eq,high.w2,q8,wax0,wax1,wax2,j6,q7,q9,y2]
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases step53 i (0) with q7|q7
      ·rcases step53 k (53) with q3|q3
       ·exfalso;linarith only[lm,high.eq,q8,wax0,j5,q4,q7,q3]
       ·linarith only[t5,w0,t2,t7,t9,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j6,q4,q3]
      ·exfalso;linarith only[t2,j5,q4,q7]
     ·exfalso;linarith only[t2,t7,high.w2,j8,q4,j1]
    ·linarith only[t5,w0,t3,t4,w4,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
    ·linarith only[t5,w0,t2,t3,w4,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t5,t6,w0,t2,t3,t4,w4,o7,o9,av,lm,high.eq,high.w2,q8,wax0,wax1]
    ·linarith only[t5,t6,w0,t2,t3,t4,w4,o7,o9,av,lm,high.eq,high.w2,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,t3,w7,w4,t0,o7,ut,av,lm,la,high.eq,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,t3,w7,w4,t0,o7,ut,av,lm,la,high.eq,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,t3,w7,w4,t0,o7,ut,av,lm,la,high.eq,q8,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x151tr1
section ProofsLocalPay72PriceProofA6463x145tr9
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
theorem pay72PriceProofA6463x145tr9:Rules53 .a 64 ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w0:=h.q.hX;have w3:=h.limit;have w4:=h.cz;have w6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,y1⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t5,t7,h.q.hK,w6,w4,t0,o7,un,ue,ezr,erz,q1,q2,j0,f8]
  ·linarith only[t5,t7,h.q.hK,w6,t0,o7,un,ue,ezr,erz,q1,q2,j0,f8,y1]
  ·rcases h.fix with q0|⟨q0,j5,j8⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith only[t5,t6,w0,t1,t3,t4,w6,w4,t0,ut,erz,az,q1,q2,q0,q4]
    ·exfalso;linarith only[q0,q4]
    ·rcases h.zeros60 with ⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩
     ·exfalso;linarith only[q0,q7]
     ·linarith only[t5,t6,w0,t7,w6,w4,w3,o7,un,uv,ez,ezr,q1,q2,q4,q9]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[q9,q3]
      ·linarith only[t5,t6,w0,t1,t7,t3,w6,w4,o7,un,ezr,erz,q1,q2,j3,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,w6,w4,w3,ut,ezr,erz,q1,q2,q0,q3]
      ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,o7,un,ez,ezr,erz,q1,q2,j4]
      ·linarith only[t5,t6,w0,t1,t3,w6,w4,ut,ez,ezr,erz,q1,q2,q0,j9,q3]
      ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,o7,un,ez,ezr,erz,q1,q2,q3]
      ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,o7,un,ez,ezr,erz,q1,q2,q3]
     ·rcases h.zero66 with q3|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[q9,q3]
      ·rcases h.vCases with q6|⟨q6,f2,g7,y0,y8,y4⟩
       ·rcases h.zero67 with q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,g1⟩|j2|j2|j2
         ·exfalso;linarith only[q0,j2]
         ·exfalso;linarith only[q9,j2]
         ·linarith only[t5,t6,w0,t1,t7,t3,t8,w6,w4,ut,erz,q1,q2,q0,q5,j2]
         ·linarith only[t5,t6,w0,t1,t3,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,g1]
         ·linarith only[t5,t6,w0,t8,w6,w4,ut,erz,q1,q2,q0,j9,j3,q3,q6,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,j2]
        ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,g1⟩|j2|j2|j2
         ·exfalso;linarith only[q0,j2]
         ·exfalso;linarith only[q9,j2]
         ·linarith only[t5,t6,w0,t7,t8,w6,w4,ut,erz,q1,q2,q0,q3,q6,f3,j2]
         ·linarith only[t5,t6,w0,t1,t3,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,g1]
         ·linarith only[t5,t6,w0,t8,w6,w4,ut,erz,q1,q2,q0,j9,j3,q3,q6,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,j2]
        ·linarith only[t5,t6,w0,t7,t8,w6,w4,ut,erz,q1,q2,q0,j3,q3,q6,q5]
        ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,g1⟩|j2|j2|j2
         ·exfalso;linarith only[q0,j2]
         ·exfalso;linarith only[q9,j2]
         ·linarith only[t5,t6,w0,t8,w6,w4,ut,erz,q1,q2,q0,j3,q3,q6,q5,j2]
         ·linarith only[t5,t6,w0,t1,t3,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,g1]
         ·linarith only[t5,t6,w0,t8,w6,w4,ut,erz,q1,q2,q0,j9,j3,q3,q6,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,j2]
        ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,g1⟩|j2|j2|j2
         ·exfalso;linarith only[q0,j2]
         ·exfalso;linarith only[q9,j2]
         ·linarith only[t5,t6,w0,t8,w6,w4,ut,erz,q1,q2,q0,j3,q3,q6,q5,j2]
         ·linarith only[t5,t6,w0,t1,t3,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,g1]
         ·linarith only[t5,t6,w0,t8,w6,w4,ut,erz,q1,q2,q0,j9,j3,q3,q6,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q6,j2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[t5,t6,w0,t7,w6,w4,o7,q1,q2,j3,q3,q6,f2,y4,vr,vw]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t5,t6,w0,t1,t7,t3,w6,w4,ut,ezr,erz,q1,q2,q0,q3,q6]
       ·linarith only[t5,t6,w0,t1,t7,t8,w6,w4,ut,ezr,erz,q1,q2,q0,q3,f2]
       ·linarith only[t5,t6,w0,t1,t7,t3,w6,w4,o7,un,ezr,erz,q1,q2,j3,q6]
       ·linarith only[t5,t6,w0,t1,t8,w6,w4,o7,ut,ezr,erz,q1,q2,j3,q3,q6]
       ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ezr,erz,q1,q2,q0,j9,q3,q6]
     ·linarith only[t5,t6,w0,t1,t3,t4,w6,w4,ut,ezr,erz,q1,q2,q0,j9,j3]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·rcases h.neg hz with q6|⟨q6,f2⟩
       ·rcases h.zero67 with q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,g1⟩|j2|j2|j2
         ·exfalso;linarith only[q0,j2]
         ·exfalso;linarith only[q9,j2]
         ·linarith only[t5,t6,w0,t7,w6,w4,re,ut,erz,hz.hw,q1,q2,q0,q3,q5,j2]
         ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,re,ut,ez,erz,q1,q2,q0,j2]
         ·linarith only[t5,t6,w0,t1,w6,w4,w3,re,ut,ez,erz,q1,q2,q0,q3,g1]
         ·linarith only[t5,t6,w0,t1,w6,w4,re,ut,ez,erz,q1,q2,q0,j3,q3,j2]
         ·linarith only[t5,t6,w0,t1,w6,w4,w3,re,ut,ez,erz,q1,q2,q0,q3,j2]
         ·linarith only[t5,t6,w0,t1,w6,w4,w3,re,ut,ez,erz,q1,q2,q0,q3,j2]
        ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,g1⟩|j2|j2|j2
         ·exfalso;linarith only[q0,j2]
         ·exfalso;linarith only[q9,j2]
         ·linarith only[t5,t6,w0,t8,w6,w4,re,ut,ue,erz,q1,q2,q0,q3,f3,j2]
         ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,re,ut,ez,erz,q1,q2,q0,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,g1]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ez,erz,q1,q2,q0,j3,q3,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,j2]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ez,erz,q1,q2,q0,j3,q3,q5]
        ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,g1⟩|j2|j2|j2
         ·exfalso;linarith only[q0,j2]
         ·exfalso;linarith only[q9,j2]
         ·linarith only[t5,t6,w0,t8,w6,w4,re,ut,erz,q1,q2,q0,j3,q3,q5,j2]
         ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,re,ut,ez,erz,q1,q2,q0,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,g1]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ez,erz,q1,q2,q0,j3,q3,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,j2]
        ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,g1⟩|j2|j2|j2
         ·exfalso;linarith only[q0,j2]
         ·exfalso;linarith only[q9,j2]
         ·linarith only[t5,t6,w0,t8,w6,w4,re,ut,erz,q1,q2,q0,j3,q3,q5,j2]
         ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,re,ut,ez,erz,q1,q2,q0,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,g1]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ez,erz,q1,q2,q0,j3,q3,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,j2]
         ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,j2]
       ·rcases h.zero67 with q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t7,t8,w6,w4,w3,re,ut,q1,q2,q0,q3,q6,q5]
        ·linarith only[t5,t6,w0,t7,t8,w6,w4,w3,re,ut,q1,q2,q0,q3,q6,f3]
        ·linarith only[t5,t6,w0,t1,t7,h.q.ha,w6,w4,re,ut,q1,q2,q0,q3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t7,w6,w4,w3,re,ut,q1,q2,q0,q3,q6,q5]
        ·linarith only[t5,t6,w0,t8,w6,w4,w3,re,ut,ue,q1,q2,q0,q3,q6,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[t5,t6,w0,t7,w6,w4,o7,q1,q2,q4,j3,q3,j4,f6,ve,vr]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t7,w6,w4,re,ut,erz,hz.hw,q1,q2,q0,q3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w6,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t4,t8,w6,w4,w3,re,ut,erz,q1,q2,q0,q3,f3]
        ·linarith only[t5,t6,w0,t1,w6,w4,re,ut,ez,erz,q1,q2,q0,j3,q3,q5]
        ·linarith only[t5,t6,w0,t4,t8,w6,w4,w3,re,ut,erz,q1,q2,q0,q3,q5]
        ·linarith only[t5,t6,w0,t1,t4,t8,w6,w4,w3,ut,erz,q1,q2,q0,q3,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t8,w6,w4,re,ut,ue,erz,q1,q2,q0,q3,f2,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w6,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,f3]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ez,erz,q1,q2,q0,j3,q3,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,q5]
       ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ez,erz,q1,q2,q0,j3,q3,q6]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t8,w6,w4,re,ut,erz,q1,q2,q0,j3,q3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w6,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,f3]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ez,erz,q1,q2,q0,j3,q3,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q9,q5]
        ·linarith only[t5,t6,w0,t8,w6,w4,re,ut,erz,q1,q2,q0,j3,q3,q6,q5]
        ·linarith only[t5,t6,w0,t1,t3,t4,t8,w6,w4,w3,ut,erz,q1,q2,q0,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,f3]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,ut,ez,erz,q1,q2,q0,j3,q3,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,q5]
        ·linarith only[t5,t6,w0,t1,t8,w6,w4,w3,ut,ez,erz,q1,q2,q0,q3,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[t5,t6,w0,t7,w6,w4,o7,q1,q2,q4,j3,q3,j4,f6,ve,vr]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·linarith only[t5,t6,w0,t1,t7,t3,h.q.ha,w6,w4,o9,ue,ezr,erz,q1,q2,j1]
  ·linarith only[t5,t6,w0,t1,t3,t4,t8,w6,o9,av,rb,ezr,erz,q1,q2,j0]
  ·linarith only[t5,t6,w0,t1,t3,t4,t8,w6,w4,o9,av,rb,ezr,erz,q1,q2]
  ·rcases h.vCases with q0|⟨q0,j5,j8,j6,f9,g6⟩
   ·rcases h.fix with q4|⟨q4,j1,f4⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q7|q7
     ·exfalso;linarith only[t3,ez,kwz,q1,q7]
     ·rcases h.zeros60 with ⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩
      ·exfalso;linarith only[q4,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 r (16) with q5|q5
        ·linarith only[t5,t6,t7,h.q.hK,w6,w4,t0,ut,q1,q2,j0,q0,q4,q7,q5]
        ·linarith only[t5,t6,t2,t7,w6,w4,t0,ut,ay,q1,q2,j0,q0,q4,j4,q6,q5]
       ·rcases step53 w (0) with q5|q5
        ·linarith only[t5,t6,t7,h.q.hK,w6,w4,t0,ut,q1,q2,j0,q0,q4,q7,q5]
        ·linarith only[t5,t6,t2,t3,h.b0,h.so,w4,t0,ut,ez,q1,q2,j0,q4,q5]
      ·linarith only[t5,t6,t2,t7,w6,h.so,w4,t0,ut,q1,q2,j0,q0,q4,j4,f0]
      ·linarith only[t5,t6,t2,t7,h.b0,h.so,w4,ut,q1,q2,j0,q0,q4,j4,f0,f1]
      ·linarith only[t5,t6,t2,t7,w6,h.so,w4,t0,ut,q1,q2,j0,q0,q4,j4,f0]
      ·linarith only[t5,t6,t2,t7,h.b0,h.so,w4,ut,q1,q2,j0,q0,q4,j4,f0,f1]
      ·linarith only[t5,t6,t2,h.b0,w6,h.so,w4,ut,q1,q2,j0,q0,q4,j4,f0,f1]
    ·rcases h.cash67 with q7|⟨q7,q9⟩
     ·exfalso;linarith only[q4,q7]
     ·rcases h.uCases with q3|⟨q3,j4,f0,f1,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with q6|q6
       ·exfalso;linarith only[t3,ez,kwz,q1,q6]
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·exfalso;linarith only[q4,q3,q5]
        ·linarith only[t5,t6,t2,t7,w6,h.so,w4,t0,q1,q2,j0,q0,q3,q6,q5]
      ·rcases splitGap53 h.q.hp (by decide) (7) with q6|q6
       ·exfalso;linarith only[t3,ez,kwz,q1,q6]
       ·rcases step53 T (10) with q5|q5
        ·linarith only[t5,t6,t2,t7,w6,w4,uk,q1,q2,j0,q0,q9,q3,f0,q6,q5]
        ·linarith only[t5,t6,t2,t7,w6,w4,t0,um,uk,q1,q2,j0,q0,q6,q5]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q4|⟨q4,j1⟩
    ·linarith only[t5,t6,t7,w6,w4,t0,o7,q1,q2,j0,q0,j6,g6,ve,q4]
    ·rcases splitGap53 h.q.hp (by decide) (8) with q7|q7
     ·exfalso;linarith only[q1,q0,ve,j1,q7]
     ·linarith only[t5,t6,t1,t7,w6,w4,t0,o7,q1,q2,j0,q0,g6,q4,q7]
  ·linarith only[t5,t6,w0,t7,w6,t0,ut,uv,uk,ez,kz,kwz,q1,q2,j0]
  ·linarith only[t5,t6,w0,t7,w6,w4,t0,ut,uv,uk,ez,kz,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[t6,w0,t7,h.q.hv.2,h.bi,h.cz,t0,o7,h.pay.floor,uv,av,uk,cm,hg,ie,q2,q0]
   ·linarith only[t6,w0,h.q.he.1,t7,h.b0,h.so,h.cz,t0,o7,un,av,cm,hg,ie,q1,q2,q0]
  ·rcases hf with q0|q0
   ·linarith only[t6,w0,t7,h.bi,h.so,h.cz,t0,o7,ut,uv,cm,hg,ie,q1,j0,q0]
   ·linarith only[t6,w0,h.q.he.1,t7,h.b0,h.so,h.cz,t0,o7,un,av,cm,hg,ie,q2,j0,q0]
  ·linarith only[w0,t7,h.bi,h.so,h.cz,t0,ut,uv,cm,hg,ie,gr,her,q1,q2,j0]
  ·linarith only[t6,w0,t7,h.q.hv.2,h.bi,h.cz,o7,h.pay.floor,uv,av,cm,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t7:=h.q.hi;have w4:=h.cz;have w6:=h.bi;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t5,t1,t7,h.b0,w8,w4,t0,o7,un,av,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t5,t7,w6,w8,w4,t0,o7,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t1,t7,h.b0,w8,w4,t0,o7,un,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t7,w6,w8,w4,t0,o7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t1,t7,h.b0,w8,w4,t0,o7,un,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t7,w6,w8,w4,t0,o7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t5,t7,h.q.hr,w6,w4,t0,o7,uk,ur,ie,hk,rv,q8,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t1,t7,h.q.ha,h.b0,w8,w4,t0,o7,av,ur,cm,ie,hs,lmu,xmu,q8,y,q0]
   ·rcases nearDiv53 nuq with q4|⟨q4,j1⟩
    ·linarith only[t7,w6,w8,w4,t0,o7,ut,uv,cm,ie,hk,lmu,xmu,q8,y,q0,q4]
    ·rcases h.bucket hg with q7|⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9⟩
     ·exfalso;linarith only[q8,q7]
     ·linarith only[t7,h.q.hr,w6,w4,t0,o7,uk,ur,ie,hk,rv,xmu,q8,y,q4,j1,q9]
     ·linarith only[t7,h.q.hr,w6,w4,t0,o7,uk,ur,ie,hk,rv,xmu,y,q4,j1,q7,q9]
     ·linarith only[t7,w6,w8,w4,t0,o7,un,uk,ue,cm,ie,hk,xmu,y,q4,j1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t9:=h.q.ha;have w0:=h.q.hX;have w4:=h.cz;have w6:=h.bi;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f5⟩|⟨q8,f5⟩|⟨q8,f5⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t3,t4,t9,w7,w8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t3,t4,t9,w7,w8,hg,hw,high.eq,wax0]
   ·linarith only[t5,w0,t3,w7,w8,w4,t0,o7,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t5,t6,w0,t1,t7,w7,w8,w4,t0,o7,un,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[t5,t1,t7,w7,w8,w4,t0,o7,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q4|q4
     ·exfalso;linarith only[t3,t4,t9,w7,w8,hg,high.eq,wax0,q4]
     ·rcases h.vCases with q7|⟨q7,q9,j9,j3,g9,y2⟩
      ·linarith only[t5,t6,t7,w7,w4,t0,ut,av,hg,la,high.eq,wax0,wax1,wax2,q0,q4,q7]
      ·exfalso;linarith only[t2,hg,high.eq,wax0,q0,q9,j3]
    ·rcases h.uCases with q4|⟨q4,j1,f4,j7,g2⟩
     ·linarith only[t5,t6,t1,t7,w6,w8,w4,t0,o7,ie,q8,wax0,wax1,wax2,q0,q4]
     ·rcases step53 r (46) with q7|q7
      ·exfalso;linarith only[t3,w7,w8,hg,ie,high.eq,wax0,q0,f4,q7]
      ·linarith only[t5,t6,t1,t7,w6,w8,w4,t0,uv,q8,wax0,wax1,wax2,q4,j1,q7]
   ·rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6,f9⟩|⟨q0,j5,j8,j6,f9⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t5,w0,t1,t7,w6,w4,o9,av,ie,lm,high.eq,high.w2,q8,wax0,wax1,wax2,j1]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
     ·rcases step53 r (42) with q7|q7
      ·exfalso;linarith only[t3,t4,t9,hg,lm,high.eq,j5,q7]
      ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
       ·rcases step53 p (158) with q6|q6
        ·exfalso;linarith only[t2,t3,t4,high.eq,q8,wax0,j5,j6,q4,q6]
        ·rcases step53 k (53) with q5|q5
         ·linarith only[t5,w0,w6,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j8,q4,q7,q3,q6,q5]
         ·linarith only[t5,w0,t7,t9,w6,w4,ut,high.eq,q8,wax1,wax2,q0,j6,q4,q7,q3,q5]
       ·exfalso;linarith only[t2,t4,hg,high.eq,high.w2,q4,q3,j4]
     ·rcases h.vCases with q7|⟨q7,q9,j9,j3,g9,y2⟩
      ·rcases h.highCash64 high with ⟨q3,j4⟩|q3|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩
       ·exfalso;linarith only[q0,q3]
       ·linarith only[t5,w0,t1,t7,w6,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j6,q4,q7,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·exfalso;linarith only[ay,j4,q6]
        ·rcases step53 p (189) with q5|q5
         ·linarith only[t5,w0,w6,w4,ut,ie,high.eq,q8,wax0,wax1,wax2,q0,j5,q4,q7,f1,q5]
         ·linarith only[t5,w0,t1,t7,w6,w4,ut,q8,wax0,wax1,wax2,q0,j5,q4,q7,j4,q5]
       ·linarith only[t5,w0,t7,w6,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j5,q4,q7,f0,f1]
      ·linarith only[t5,w0,t7,w6,w4,o7,ie,high.eq,q8,wax0,wax1,wax2,j6,q4,q7,q9,y2]
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases step53 k (53) with q7|q7
      ·exfalso;linarith only[t2,lm,high.eq,q8,wax0,j5,q4,q7]
      ·linarith only[t5,w0,t7,t9,w6,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j8,j6,q4,q7]
     ·exfalso;linarith only[t2,t7,high.w2,j8,q4,j1]
    ·linarith only[t5,w0,t1,t3,w6,w4,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
    ·linarith only[t5,w0,t1,t3,w6,w4,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t5,t6,w0,t1,t7,w6,w4,o9,ut,av,ie,lm,high.eq,high.w2,q8,wax0,wax1]
    ·linarith only[t5,t6,w0,t1,t7,w6,w4,o9,ut,av,ie,lm,high.eq,high.w2,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t1,t7,w7,w8,w4,t0,o7,un,av,ie,lm,high.eq,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t1,t7,w7,w8,w4,t0,o7,un,av,ie,lm,high.eq,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t1,t7,w7,w8,w4,t0,o7,un,av,ie,lm,high.eq,q8,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x145tr9
section ProofsLocalPay71PriceProofA6463x183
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
theorem pay71PriceProofA6463x183:Rules53 .a 512 ⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w0:=h.q.hX;have w3:=h.limit;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,y1⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t5,t7,h.q.hK,w7,w4,t0,un,ut,ue,ezr,erz,q1,q2,j0,f8]
  ·linarith only[t5,t7,h.q.hK,w7,t0,un,ut,ue,ezr,erz,q1,q2,j0,f8,y1]
  ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
   ·exfalso;linarith only[t1,t3,t4,w7,w8,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·rcases splitGap53 h.modT (by decide) (258) with q7|q7
     ·linarith only[t5,t6,w0,t1,t3,h.q.ha,w7,w4,o9,ezr,erz,az,q1,q2,j1,q7]
     ·linarith only[t5,t6,w0,t1,t3,t4,t8,h.q.ha,w7,w4,o9,ezr,erz,q1,q2,q7]
   ·rcases h.zeros60 with ⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩
    ·rcases h.cash67 with q7|⟨q7,q9⟩
     ·exfalso;linarith only[q4,q7]
     ·linarith only[t5,t6,w0,t1,t3,w7,w4,av,ez,ezr,erz,az,q1,q2,q0,q9]
    ·linarith only[t5,t6,w0,t1,t8,w7,w4,w3,ut,ez,ezr,q1,q2,q0,q4,j1]
    ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
     ·exfalso;linarith only[q4,q7]
     ·exfalso;linarith only[j1,q7]
     ·linarith only[t5,t6,w0,t3,w7,w4,o7,un,ezr,erz,hz.hw,q1,q2,f4,j7,q7]
     ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,o9,ut,ez,erz,q1,q2,q4,q7]
     ·linarith only[t5,t6,w0,t1,t8,w7,w4,w3,o7,un,ez,ezr,q1,q2,q7,q9]
     ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,ut,erz,q1,q2,q4,f4,q7]
     ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q7]
     ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,w3,ut,erz,q1,q2,q4,q7]
    ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
     ·exfalso;linarith only[q4,q7]
     ·exfalso;linarith only[j1,q7]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,o7,un,ezr,hz.hw,q1,q2,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,o7,un,ez,ezr,q1,q2,q3,j4]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,o7,un,ez,ezr,hz.hw,q1,q2,j7,q3]
      ·linarith only[t5,t6,w0,t1,w7,w4,w3,o7,ut,ez,ezr,erz,hz.hw,q1,q2,q3]
      ·linarith only[t5,t6,w0,t1,w7,w4,w3,o7,ut,ez,ezr,erz,hz.hw,q1,q2,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,ut,ezr,erz,q1,q2,q4,j7,q9,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,j4]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
     ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,ez,erz,q1,q2,q4,j7,q7]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,ut,ezr,erz,q1,q2,q4,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,j4]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,ut,ezr,erz,q1,q2,q4,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,w7,w4,w3,ut,ez,erz,hz.hw,q1,q2,q4,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,j4]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
    ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,ez,erz,q1,q2,q4,f4,j7]
    ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
     ·exfalso;linarith only[q4,q7]
     ·exfalso;linarith only[j1,q7]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,erz,q1,q2,q4,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,w7,w4,w3,ut,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,j4]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,o7,un,ezr,hz.hw,q1,q2,q7,q9,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,q7,q3]
      ·linarith only[t5,t6,w0,t1,t4,t8,w7,w4,w3,o7,un,ezr,q1,q2,q3,j4]
      ·linarith only[t5,t6,w0,t1,t4,w7,w4,o7,ut,ezr,erz,hz.hw,q1,q2,j7,q3]
      ·linarith only[t5,t6,w0,t1,t4,w7,w4,w3,o7,ut,ezr,erz,hz.hw,q1,q2,q3]
      ·linarith only[t5,t6,w0,t1,t4,w7,w4,w3,o7,ut,ezr,erz,hz.hw,q1,q2,q3]
     ·linarith only[t5,t6,w0,t1,t3,t4,w7,w4,o7,ut,ezr,erz,q1,q2,j7,q7]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,ut,ezr,erz,q1,q2,q4,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,q7,q3]
      ·linarith only[t5,t6,w0,t1,t4,t8,w7,w4,w3,o7,un,ezr,q1,q2,q3,j4]
      ·linarith only[t5,t6,w0,t1,t3,t4,w7,w4,o7,ut,ezr,erz,q1,q2,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,w3,ut,erz,q1,q2,q4,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,w3,ut,erz,q1,q2,q4,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,ut,ezr,erz,q1,q2,q4,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,q7,q3]
      ·linarith only[t5,t6,w0,t1,t4,t8,w7,w4,w3,o7,un,ezr,q1,q2,q3,j4]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,ut,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,w3,ut,erz,q1,q2,q4,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,w3,ut,erz,q1,q2,q4,q3]
    ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
     ·exfalso;linarith only[q4,q7]
     ·exfalso;linarith only[j1,q7]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,erz,q1,q2,q4,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,j4]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,ez,erz,q1,q2,q4,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,o7,un,ezr,hz.hw,q1,q2,j7,q9,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,q7,q3]
      ·linarith only[t5,t6,w0,t1,t4,t8,w7,w4,w3,o7,un,ezr,q1,q2,q3,j4]
      ·linarith only[t5,t6,w0,t1,t4,w7,w4,o7,ut,ezr,erz,hz.hw,q1,q2,j7,q3]
      ·linarith only[t5,t6,w0,t1,t4,w7,w4,w3,o7,ut,ezr,erz,hz.hw,q1,q2,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,w3,ut,erz,q1,q2,q4,q3]
     ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,ut,ez,erz,q1,q2,q4,j7,q7]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,ut,ezr,erz,q1,q2,q4,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,q7,q3]
      ·linarith only[t5,t6,w0,t1,t4,t8,w7,w4,w3,o7,un,ezr,q1,q2,q3,j4]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,o7,ut,ez,ezr,erz,q1,q2,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,o7,ut,ez,ezr,erz,q1,q2,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,o7,ut,ez,ezr,erz,q1,q2,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[t5,t6,w0,t1,t8,w7,w4,ut,ezr,erz,q1,q2,q4,j7,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,ut,ez,erz,q1,q2,q4,q7,q3]
      ·linarith only[t5,t6,w0,t1,t3,t4,t8,w7,w4,w3,ut,erz,q1,q2,q4,j4]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,o7,ut,ez,ezr,erz,q1,q2,j7,q3]
      ·linarith only[t5,t6,w0,t1,t3,w7,w4,w3,o7,ut,ez,ezr,erz,q1,q2,q3]
      ·linarith only[t5,t6,w0,t1,t3,t8,w7,w4,w3,ut,ez,erz,q1,q2,q4,q3]
  ·linarith only[t5,t6,w0,t1,t3,t4,t8,h.q.ha,w7,o9,rb,ezr,erz,q1,q2,j0]
  ·linarith only[t5,t6,w0,t1,t3,t4,t8,h.q.ha,w7,w4,o9,rb,ezr,erz,q1,q2]
  ·rcases h.fix with q0|⟨q0,j5,j8⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with q4|q4
    ·exfalso;linarith only[t3,ez,kwz,q1,q4]
    ·rcases h.neg hz with q7|⟨q7,q9⟩
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·rcases h.zeros60 with ⟨q6,f2⟩|⟨q6,f2⟩|⟨q6,f2,g7,y0⟩|⟨q6,f2,g7,y0⟩|⟨q6,f2,g7,y0⟩|⟨q6,f2,g7,y0⟩|⟨q6,f2,g7,y0⟩
       ·exfalso;linarith only[q0,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·linarith only[t5,t6,t7,w7,w8,w4,t0,ut,ay,q1,q2,j0,q0,q4,q3,f2,q5]
        ·rcases step53 w (0) with j2|j2
         ·linarith only[t5,t6,t1,t7,w7,w4,t0,ut,q1,q2,j0,q0,q4,q3,j2]
         ·linarith only[t5,t6,t2,t3,w7,w8,w4,t0,ut,ez,q1,q2,j0,q0,j2]
       ·linarith only[t5,t6,t2,t3,w7,w8,w4,o9,ut,ez,q1,q2,j0,q0,f2,g7]
       ·linarith only[t5,t6,t2,w7,w8,w4,ut,ez,q1,q2,j0,q0,q3,f2,g7,y0]
       ·linarith only[t5,t6,t2,t3,w7,w8,w4,o9,ut,ez,q1,q2,j0,q0,f2,g7]
       ·linarith only[t5,t6,t2,w7,w8,w4,ut,ez,q1,q2,j0,q0,q3,f2,g7,y0]
       ·linarith only[t5,t6,t2,t3,w7,w8,w4,ut,ez,q1,q2,j0,q0,f2,g7,y0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[t5,t6,t7,w7,w4,t0,o7,q1,q2,j0,q7,q3,f1,f6,ve]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·linarith only[t5,t6,t7,w7,w4,t0,ut,kwz,q1,q2,j0,q0,q4,q7,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[t5,t6,t7,w7,w4,t0,o7,kz,q1,q2,j0,q9,q3,f6,ve]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·rcases h.uCases with q7|⟨q7,q9,j9,j3,g9⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·exfalso;linarith only[t3,ez,kwz,q1,q3]
      ·linarith only[t5,t6,t2,t7,w7,w8,w4,t0,q1,q2,j0,q0,j5,q7,q3]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·exfalso;linarith only[t3,ez,kwz,q1,q3]
      ·rcases step53 T (10) with q6|q6
       ·linarith only[t5,t6,t2,t7,w7,w4,t0,uk,q1,q2,j0,j5,j1,q7,j9,q6]
       ·rcases splitGap53 h.modT (by decide) (2) with q5|q5
        ·exfalso;linarith only[um,q6,q5]
        ·linarith only[t5,t6,t2,t7,w7,w4,t0,um,uk,q1,q2,j0,j5,q3,q5]
  ·linarith only[t5,t6,w0,t2,t7,w7,t0,ut,uv,uk,ez,kwz,q1,q2,j0]
  ·linarith only[t5,t6,w0,t2,t7,w7,w4,t0,ut,uv,uk,ez,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t2:=h.q.he.2;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[t6,w0,t2,t7,h.b0,h.cz,t0,h.pay.floor,ut,uv,av,uk,cm,hg,ie,q2,q0]
   ·linarith only[t6,w0,t2,t7,h.q.ha,h.b0,h.so,h.cz,t0,h.pay.pole.1,un,av,cm,hg,q1,q2,q0]
  ·rcases hf with q0|q0
   ·linarith only[t6,w0,t2,t7,h.b0,h.so,h.cz,t0,ut,uv,cm,hg,ie,q1,j0,q0]
   ·linarith only[t6,w0,t2,t7,h.q.ha,h.b0,h.so,h.cz,t0,h.pay.pole.1,un,av,cm,hg,q2,j0,q0]
  ·linarith only[w0,t2,t7,h.b0,h.so,h.cz,t0,ut,uv,cm,ie,gr,her,q1,q2,j0]
  ·linarith only[t6,w0,t2,t7,h.b0,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t2:=h.q.he.2;have t5:=h.q.hc;have t7:=h.q.hi;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,h.q.ha,w7,w8,w4,t0,o7,un,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t5,t2,t7,w7,w8,w4,t0,o7,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,h.q.ha,w7,w8,w4,t0,o7,un,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t2,t7,w7,w8,w4,t0,o7,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,h.q.ha,w7,w8,w4,t0,o7,un,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t2,t7,w7,w8,w4,t0,o7,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,j5,j8,j6,f9,g6⟩
    ·rcases step53 w (0) with q4|q4
     ·linarith only[t5,t7,w7,w4,t0,o7,un,uk,ue,hk,q8,wax0,wax1,wax2,q0,q4]
     ·rcases h.uCases with q7|⟨q7,q9,j9,j3,g9⟩
      ·linarith only[t5,t2,h.q.hv.1,w7,w8,w4,t0,o7,re,hs,q8,wax0,wax1,wax2,q4,q7]
      ·linarith only[t5,t2,t7,w7,w4,t0,uk,ur,q8,wax0,wax1,wax2,q0,q4,q7,q9]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
     ·exfalso;linarith only[t2,vr,q4]
     ·linarith only[t5,t2,t7,w7,w8,w4,t0,o7,hk,q8,wax0,wax1,wax2,q0,g6,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t2,t7,h.q.ha,w7,w8,w4,t0,o7,un,av,cm,hk,hX,lmu,xmu,q8,y,q0]
   ·rcases nearDiv53 nuq with q4|⟨q4,j1⟩
    ·linarith only[t2,t7,w7,w8,w4,t0,o7,uv,cm,ie,hk,lmu,xmu,q8,y,q0,q4]
    ·rcases h.bucket hg with q7|⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9⟩
     ·exfalso;linarith only[q8,q7]
     ·linarith only[t2,t7,w7,w8,w4,t0,ut,uv,ue,hk,rv,xmu,q8,y,q4,j1,q9]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·rcases step53 w (0) with q6|q6
       ·linarith only[t7,w7,w4,t0,o7,un,uk,ue,hk,xmu,y,q4,j1,q7,q9,q3,q6]
       ·rcases h.uCases with q5|⟨q5,f3,y5,y9,y6⟩
        ·linarith only[t2,h.q.hv.1,w7,w8,w4,t0,o7,re,hs,xmu,y,q4,j1,q7,q9,q6,q5]
        ·linarith only[t2,t7,w7,w4,t0,uk,ur,xmu,y,q4,j1,q7,q9,q3,q6,q5,f3]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·exfalso;linarith only[t2,vr,q6]
       ·linarith only[t2,t7,w7,w8,w4,t0,o7,hk,xmu,y,q4,j1,q7,q9,q3,f6,q6]
     ·linarith only[t2,t7,w7,w8,w4,t0,ut,uv,ue,cm,hk,rv,xmu,y,q4,j1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t9:=h.q.ha;have w0:=h.q.hX;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f5⟩|⟨q8,f5⟩|⟨q8,f5⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t3,t4,t9,w7,w8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t3,t4,t9,w7,w8,hg,hw,high.eq,wax0]
   ·linarith only[t5,w0,t2,t3,w7,w4,t0,o7,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (230) with q0|q0
    ·linarith only[t5,t6,w0,t2,t7,w7,w4,t0,o7,un,av,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[t5,t6,w0,t2,t7,w7,w8,w4,t0,ut,uv,ie,q8,wax0,wax1,q0]
   ·linarith only[t5,t2,t7,w7,w4,t0,o7,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases step53 r (358) with q7|q7
      ·rcases splitGap53 h.q.hp (by decide) (178) with q3|q3
       ·exfalso;linarith only[t2,t3,t4,t9,w7,w8,hg,high.eq,wax0,q3]
       ·exfalso;linarith only[t3,t9,w7,w8,hg,ie,high.eq,wax0,q7,q3]
      ·rcases h.uCases with q3|⟨q3,j4,f0,f1,g0⟩
       ·linarith only[t5,t6,t2,t7,w7,w8,w4,t0,o7,q8,wax0,wax1,wax2,q4,q7,q3]
       ·exfalso;linarith only[t2,t3,t4,w7,w8,hg,high.eq,wax0,q0,f0]
     ·exfalso;linarith only[t2,hg,high.eq,wax0,q0,j1,j7]
    ·linarith only[t5,t6,t2,t7,w7,w8,w4,t0,ut,uv,ie,q8,wax0,wax1,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6,f9⟩|⟨q0,j5,j8,j6,f9⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exfalso;linarith only[q0,q4]
     ·rcases h.vCases with q7|⟨q7,q9,j9,j3,g9,y2⟩
      ·rcases splitGap53 h.modT (by decide) (174) with q3|q3
       ·linarith only[t5,w0,t2,t9,w7,w4,o9,av,lm,high.eq,q8,wax0,wax1,wax2,j1,q7,q3]
       ·linarith only[t5,w0,t2,t3,t4,w7,w4,o9,av,lm,high.eq,high.w2,q8,wax0,wax1,wax2,q3]
      ·exfalso;linarith only[q0,g9]
    ·rcases step53 p (1653) with q4|q4
     ·linarith only[t5,w0,t2,t3,w7,w4,ut,ie,high.eq,q8,wax0,wax1,wax2,q0,j8,j6,q4]
     ·rcases h.vCases with q7|⟨q7,q9,j9,j3,g9,y2⟩
      ·rcases step53 k (426) with q3|q3
       ·linarith only[t5,w0,t9,w7,w4,ut,lm,high.w2,q8,wax0,wax1,wax2,q0,j8,q4,q7,q3]
       ·linarith only[t5,w0,t2,t9,w7,w4,ut,high.eq,q8,wax0,wax1,wax2,q0,j8,j6,q7,q3]
      ·linarith only[t5,w0,t2,t4,w7,w4,o7,high.eq,high.w2,q8,wax0,wax1,wax2,j6,q7,q9,y2]
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·linarith only[t5,w0,t2,w7,w4,ut,lm,high.eq,high.w5,q8,wax0,wax1,wax2,q0,j5,j6,q4]
     ·exfalso;linarith only[t2,t7,high.w2,j8,q4,j1]
    ·linarith only[t5,w0,t3,t4,w7,w4,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
    ·linarith only[t5,w0,t2,t3,w7,w4,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t5,t6,w0,t2,t3,w7,w4,o9,ut,av,ie,lm,high.eq,high.w2,q8,wax0,wax1]
    ·linarith only[t5,t6,w0,t2,t3,w7,w4,o9,ut,av,ie,lm,high.eq,high.w2,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,w7,w4,t0,o7,un,av,lm,la,high.eq,high.w2,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,w7,w4,t0,o7,un,av,lm,la,high.eq,high.w2,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,w7,w4,t0,o7,un,av,lm,la,high.eq,high.w2,q8,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA6463x183
section ProofsLocalPay72PriceProofA6463x119gen71br14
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
theorem pay72PriceProofA6463x119gen71br14 {P:ℤ} (hp0:256≤P):Rules53 .a P ⟨10000003000,9790651988,-9398112841,2791596085,4884608083,-7676203768,0,0,2374760707,120,139567346,10118507910,-4537440441,1176158931,285905269,151140755,196026487⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w0:=h.q.hX;have w3:=h.limit;have w4:=h.cz;have w6:=h.bi;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,y1⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t5,t7,h.q.hs,w6,w4,t0,o7,un,ue,ezr,erz,q1,q2,j0,f8]
  ·linarith only[t5,t7,h.q.hs,w6,t0,o7,un,ue,hmin,ezr,erz,q1,q2,j0,f8,y1]
  ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩
   ·linarith only[t5,t6,w0,t1,t3,t8,w6,w4,av,hmin,ez,ezr,erz,q1,q2,q0,j5]
   ·linarith only[t5,t6,w0,t2,t7,w6,w4,w3,o7,ut,rb,hmin,ez,ezr,q1,q2,j5]
   ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,w3,o7,ut,hmin,ezr,erz,q1,q2,j6]
   ·rcases h.zero66 with q4|q4|q4|q4
    ·exfalso;linarith only[q0,q4]
    ·exfalso;linarith only[j5,q4]
    ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
     ·exfalso;linarith only[q0,q7]
     ·exfalso;linarith only[j5,q7]
     ·linarith only[t5,t6,w0,t1,t7,w6,w4,w3,o7,ut,hmin,ezr,erz,hz.hw,q1,q2,q7]
     ·linarith only[t5,t6,w0,t1,t7,t3,w6,w4,w3,o7,un,hmin,ezr,erz,q1,q2,q9]
     ·linarith only[t5,t6,w0,t1,t7,t3,h.q.ha,w6,w4,o7,ut,hmin,erz,q1,q2,j6,q7]
     ·linarith only[t5,t6,w0,t1,t7,t3,w6,w4,w3,o7,un,hmin,ezr,erz,q1,q2,q7]
     ·linarith only[t5,t6,w0,t1,t7,t3,w6,w4,w3,o7,un,hmin,ezr,erz,q1,q2,q7]
    ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
     ·exfalso;linarith only[q0,q7]
     ·exfalso;linarith only[j5,q7]
     ·linarith only[t5,t6,w0,t7,t3,w6,w4,o7,un,hmin,ezr,erz,q1,q2,j6,q4,q7]
     ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,o7,ut,hmin,ezr,erz,q1,q2,q4,q9]
     ·linarith only[t5,t6,w0,t7,t3,t8,h.q.ha,w6,w4,o7,ut,hmin,erz,q1,q2,j6,q7]
     ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,o7,ut,hmin,ezr,erz,q1,q2,q4,q7]
     ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,o7,ut,hmin,ezr,erz,q1,q2,q4,q7]
   ·linarith only[t5,t6,w0,t3,w6,w4,o7,re,ut,av,ue,hmin,erz,q1,q2,j8,j6]
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·exfalso;linarith only[t1,t3,h.q.hv.2,w7,w8,hmin,az,hz.hw,q1,q4]
    ·exfalso;linarith only[q0,q4]
    ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
     ·exfalso;linarith only[q0,q7]
     ·exfalso;linarith only[j5,q7]
     ·linarith only[t5,t6,w0,t1,t7,t3,t8,w6,w4,w3,o7,ut,hmin,erz,q1,q2,q7]
     ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,w3,o7,ut,hmin,ezr,erz,q1,q2,q9]
     ·linarith only[t5,t6,w0,t7,t8,w6,w4,o7,ut,ue,hmin,ezr,erz,q1,q2,j6,q7]
     ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,w3,o7,ut,hmin,ezr,erz,q1,q2,q7]
     ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,w3,o7,ut,hmin,ezr,erz,q1,q2,q7]
   ·rcases h.zero67 with q4|q4|q4|⟨q4,j1⟩|q4|q4|q4
    ·exfalso;linarith only[q0,q4]
    ·exfalso;linarith only[j5,q4]
    ·linarith only[t5,t6,w0,t1,t7,t3,t8,w6,w4,w3,o7,ut,hmin,erz,q1,q2,q4]
    ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,w3,o7,ut,hmin,ezr,erz,q1,q2,j1]
    ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,o7,ut,ue,hmin,erz,q1,q2,j6,q4]
    ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,w3,o7,ut,hmin,ezr,erz,q1,q2,q4]
    ·linarith only[t5,t6,w0,t7,t3,t8,w6,w4,w3,o7,ut,hmin,ezr,erz,q1,q2,q4]
  ·linarith only[t5,t6,w0,t1,t3,t8,w6,o7,ut,rb,hmin,ez,erz,q1,q2,j0]
  ·linarith only[t5,t6,w0,t1,t3,t8,w6,w4,o7,ut,rb,hmin,ez,erz,q1,q2]
  ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·exfalso;linarith only[t3,ez,kwz,q0]
   ·rcases h.neg hz with q4|⟨q4,j1⟩
    ·rcases h.vCases with q7|⟨q7,q9,j9,j3,g9,y2⟩
     ·rcases h.zeros60 with ⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩|⟨q3,j4,f0,f1⟩
      ·linarith only[t5,t6,t2,t7,w6,w4,t0,av,uk,hmin,q1,q2,j0,q0,q7,q3,j4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 e (0) with q5|q5
        ·linarith only[t5,t6,t3,w7,w8,w4,t0,o7,ut,hmin,q1,q2,j0,q0,q4,q5]
        ·linarith only[t5,t6,t7,w6,w4,t0,o7,ut,ay,hmin,q1,q2,j0,q0,q7,j4,q6,q5]
       ·rcases step53 w (0) with q5|q5
        ·linarith only[t5,t6,t1,t7,w6,w4,t0,o7,ut,hmin,q1,q2,j0,q0,q7,q5]
        ·linarith only[t5,t6,t2,t3,w7,w8,w4,t0,o7,ut,hmin,ez,q1,q2,j0,q5]
      ·linarith only[t5,t6,t2,t7,w7,w8,w4,o7,h.pay.floor,ut,hmin,q1,q2,j0,q7,j4,f0]
      ·linarith only[t5,t6,t2,t7,w7,w8,w4,o7,ut,hmin,q1,q2,j0,q7,j4,f0,f1]
      ·linarith only[t5,t6,t2,t7,w7,w8,w4,o7,h.pay.floor,ut,hmin,q1,q2,j0,q7,j4,f0]
      ·linarith only[t5,t6,t2,t7,w7,w8,w4,o7,ut,hmin,q1,q2,j0,q7,j4,f0,f1]
      ·linarith only[t5,t6,t2,t7,w7,w8,w4,o7,ut,hmin,q1,q2,j0,q7,j4,f0,f1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
      linarith only[t5,t6,t7,w6,w4,t0,o7,hmin,q1,q2,j0,q4,q7,j3,y2,ve]
    ·rcases h.vCases with q7|⟨q7,q9,j9,j3,g9,y2⟩
     ·linarith only[t5,t6,t7,w6,w4,t0,un,ut,hmin,kwz,q1,q2,j0,q0,q4,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
      linarith only[t5,t6,t7,w6,w4,t0,o7,hmin,q1,q2,j0,q4,j1,q7,y2,ve]
  ·linarith only[t5,t6,w0,t2,t7,w6,t0,o7,ut,hmin,ez,kz,kwz,q1,q2,j0]
  ·linarith only[t5,t6,w0,t2,t7,w6,w4,t0,o7,ut,hmin,ez,kz,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t2:=h.q.he.2;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,t6,w0,t2,t7,h.q.hv.2,h.q.hK,h.bi,h.cz,t0,o7,ut,hmin,hg,q2,q0]
   ·linarith only[h.q.hc,t6,w0,t2,t7,h.q.ha,h.b0,h.so,h.cz,t0,o7,ut,av,hmin,hg,q1,q2,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,t6,w0,t2,t7,h.b0,h.so,h.cz,t0,o7,ut,hmin,hg,ie,q1,j0,q0]
   ·linarith only[h.q.hc,t6,w0,t2,t7,h.q.ha,h.b0,h.so,h.cz,t0,o7,ut,av,hmin,hg,q2,j0,q0]
  ·linarith only[w0,t2,t7,h.b0,h.so,h.cz,t0,o7,ut,cm,hmin,ie,gr,her,q1,q2,j0]
  ·linarith only[t6,w0,t2,t7,h.bi,h.cz,o7,h.pay.floor,ut,av,cm,hmin,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t2:=h.q.he.2;have t5:=h.q.hc;have t7:=h.q.hi;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,h.q.ha,h.bi,w4,t0,o7,ut,av,hmin,hg,hk,hs,hX,lmu,wax0,wax1,q0]
    ·linarith only[t5,t2,t7,w7,w8,w4,t0,o7,ut,hmin,hg,ie,hk,hL,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,h.q.ha,h.bi,w4,t0,o7,ut,av,hmin,hg,hk,hs,xmu,wax0,wax1,wax3,q0]
    ·linarith only[t5,t2,t7,h.q.hv.2,w7,w8,w4,t0,o7,ut,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t7,h.q.ha,h.bi,w4,t0,o7,ut,av,hmin,hg,hk,hs,lmu,wax0,wax2,wax3,q0]
    ·linarith only[t5,t2,t7,w7,w8,w4,t0,o7,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,j5,j8,j6,f9,g6⟩
    ·rcases step53 w (0) with q4|q4
     ·linarith only[t5,t7,h.bi,w4,t0,o7,h.oddLimit,un,ue,yn,hmin,hk,q8,wax0,wax1,wax2,q0,q4]
     ·linarith only[t5,t2,h.q.hv.1,w7,w8,w4,t0,o7,re,ut,hmin,hs,q8,wax0,wax1,wax2,q4]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
     ·exfalso;linarith only[t2,vr,q4]
     ·linarith only[t5,t2,t7,w7,w8,w4,t0,o7,hmin,hk,q8,wax0,wax1,wax2,q0,g6,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t2,t7,h.q.ha,h.bi,w4,t0,o7,re,ut,av,cm,hmin,hk,hs,lmu,xmu,q8,y,q0]
   ·rcases nearDiv53 nuq with q4|⟨q4,j1⟩
    ·linarith only[t2,t7,w7,w8,w4,t0,o7,ut,cm,hmin,ie,hk,lmu,xmu,q8,y,q0,q4]
    ·rcases h.bucket hg with q7|⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9⟩
     ·exfalso;linarith only[hmin,q8,q7]
     ·linarith only[t2,t7,w7,w8,w4,t0,o7,ut,ue,hmin,hk,rv,xmu,q8,y,q4,j1,q9]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·rcases step53 w (0) with q6|q6
       ·linarith only[t7,h.bi,w4,t0,o7,h.oddLimit,un,ue,yn,cm,hmin,hk,xmu,y,q4,j1,q7,q3,q6]
       ·linarith only[t2,h.q.hv.1,w7,w8,w4,t0,o7,re,ut,cm,hmin,hs,xmu,y,q4,j1,q7,q6]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·exfalso;linarith only[t2,vr,q6]
       ·linarith only[t2,t7,w7,w8,w4,t0,o7,cm,hmin,hk,xmu,y,q4,j1,q7,q3,f6,q6]
     ·linarith only[t2,t7,w7,w8,w4,t0,o7,ut,ue,cm,hmin,hk,rv,xmu,y,q4,j1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t9:=h.q.ha;have w0:=h.q.hX;have w4:=h.cz;have w6:=h.bi;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f5⟩|⟨q8,f5⟩|⟨q8,f5⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t3,t4,t9,w7,w8,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t3,t4,t9,w7,w8,hmin,hg,hw,high.eq,wax0]
   ·linarith only[t5,w0,t2,t3,t9,w7,w4,t0,o7,ut,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t5,t6,w0,t2,t7,t9,w7,w4,t0,o7,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[t5,t2,t7,t9,w7,w4,t0,o7,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 htri (by decide) (12) with q0|q0
    ·rcases step53 i (0) with q4|q4
     ·exfalso;linarith only[t2,t3,t9,w7,hmin,hg,la,high.eq,wax0,q0,q4]
     ·linarith only[t5,t6,t2,t4,t9,w7,w8,w4,t0,o7,ut,hmin,hg,high.eq,wax0,wax1,wax2,q4]
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases splitMultiple53 hkpe (by decide) (43) with q7|q7
      ·rcases splitMultiple53 h.hd (by decide) (16) with q3|q3
       ·linarith only[t5,t6,t2,t7,w7,w4,t0,un,ut,la,high.eq,q8,wax1,wax2,q0,q4,q3]
       ·exfalso;linarith only[h.q.he.1,t3,t9,w7,w8,hg,ie,wax0,q0,q7,q3]
      ·rcases splitMultiple53 hgap (by decide) (40) with q3|q3
       ·linarith only[t5,t6,t2,t7,w7,w8,w4,t0,o7,ut,hg,high.eq,wax0,wax1,wax2,q4,q7,q3]
       ·rcases splitMultiple53 h.hd (by decide) (16) with q6|q6
        ·exfalso;linarith only[t2,wax0,q7,q3,q6]
        ·rcases splitMultiple53 htri (by decide) (13) with q5|q5
         ·rcases step53 i (0) with j2|j2
          ·exfalso;linarith only[t2,t3,t9,w7,hg,la,high.eq,wax0,q6,q5,j2]
          ·linarith only[t5,t6,t2,t9,w7,w8,w4,t0,o7,ut,hg,high.eq,wax0,wax1,wax2,q0,q4,j2]
         ·rcases splitMultiple53 h.hd (by decide) (17) with j2|j2
          ·linarith only[t5,t6,t2,t7,w7,w8,w4,t0,o7,ut,q8,wax0,wax1,wax2,q4,q5,j2]
          ·rcases splitMultiple53 hgap (by decide) (43) with f7|f7
           ·linarith only[t5,t6,t2,t7,w7,w8,w4,t0,o7,ut,hg,high.eq,wax0,wax1,wax2,q4,j2,f7]
           ·rcases splitMultiple53 h.hd (by decide) (18) with g3|g3
            ·exfalso;linarith only[t2,high.eq,q8,q5,f7,g3]
            ·linarith only[t5,t6,t2,t7,t9,w7,w4,t0,o7,ut,hg,la,high.eq,wax0,wax1,wax2,q4,g3]
     ·rcases splitMultiple53 htri (by decide) (14) with q7|q7
      ·exfalso;linarith only[t2,hmin,hg,high.eq,wax0,j1,j7,q7]
      ·rcases splitMultiple53 h.hd (by decide) (16) with q3|q3
       ·linarith only[t5,t6,t2,t7,w6,w4,t0,o7,high.eq,q8,wax0,wax1,wax2,q4,j1,g5,q7,q3]
       ·rcases splitMultiple53 hgap (by decide) (40) with q6|q6
        ·linarith only[t5,t6,t7,w6,w4,o7,o9,ie,high.eq,q8,wax0,wax1,wax2,q4,j1,g5,q3,q6]
        ·rcases splitMultiple53 h.hd (by decide) (17) with q5|q5
         ·exfalso;linarith only[t2,hg,wax0,j1,j7,q7,q6,q5]
         ·linarith only[t5,t6,t2,t7,w7,w8,w4,t0,o7,hg,high.eq,wax0,wax1,wax2,q4,j1,g5,q5]
   ·rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6,f9⟩|⟨q0,j5,j8,j6,f9⟩
    ·linarith only[t5,w0,t2,t4,w6,w4,uv,av,hmin,lm,high.eq,high.w2,q8,wax0,wax1,wax2,q0,j5]
    ·rcases splitMultiple53 hrp (by decide) (-44) with q4|q4
     ·rcases splitMultiple53 hkpe (by decide) (54) with q7|q7
      ·exfalso;linarith only[t2,t3,t4,t9,lm,q8,wax0,j5,q4,q7]
      ·rcases splitMultiple53 h.hd (by decide) (16) with q3|q3
       ·exfalso;linarith only[t2,high.eq,wax0,q4,q7,q3]
       ·rcases step53 p (853) with q6|q6
        ·linarith only[t5,w0,t2,t3,w6,w4,o7,ut,ie,high.eq,q8,wax0,wax1,wax2,j8,j6,q3,q6]
        ·rcases splitMultiple53 h.hd (by decide) (17) with q5|q5
         ·rcases h.vCases with j2|⟨j2,g1,o5,o6,o2,o3⟩
          ·rcases splitMultiple53 hgre (by decide) (1) with f7|f7
           ·linarith only[t5,w0,t9,w6,w4,o7,ut,lm,high.eq,q8,wax0,wax1,wax2,j8,j6,q3,j2,f7]
           ·linarith only[t5,w0,t2,t9,w6,w4,o7,ut,high.eq,q8,wax0,wax1,wax2,j8,q6,q5,j2,f7]
          ·linarith only[t5,w0,t2,t7,w6,w4,o7,high.eq,high.w2,q8,wax0,wax1,wax2,j6,q3,j2,g1,o3]
         ·linarith only[t5,w0,t2,t3,t9,w6,w4,o7,ut,high.eq,high.w2,q8,wax0,wax1,wax2,j8,j6,q5]
     ·linarith only[t5,w0,t2,w6,w4,o7,un,av,hmin,high.eq,high.w2,q8,wax0,wax1,wax2,j8,j6,q4]
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with q7|q7
      ·rcases step53 w (341) with q3|q3
       ·linarith only[t5,w0,t2,t7,t9,w6,w4,o7,ut,hmin,hg,high.eq,wax0,wax1,wax2,j6,q4,q3]
       ·rcases splitMultiple53 h.hd (by decide) (16) with q6|q6
        ·linarith only[t5,w0,t2,w6,w4,o7,ut,lm,high.eq,q8,wax0,wax1,wax2,j5,j6,q4,q3,q6]
        ·rcases splitMultiple53 hrp (by decide) (-46) with q5|q5
         ·rcases splitMultiple53 h.hd (by decide) (17) with j2|j2
          ·exfalso;linarith only[high.eq,q8,q7,q5,j2]
          ·rcases splitMultiple53 hrp (by decide) (-49) with f7|f7
           ·rcases splitMultiple53 hkpe (by decide) (61) with g3|g3
            ·exfalso;linarith only[t9,lm,high.eq,high.w2,q8,wax0,j5,q7,f7,g3]
            ·linarith only[t5,w0,t2,t7,w6,w4,o7,ut,lm,high.eq,q8,wax0,wax1,wax2,j6,q4,q7,g3]
           ·linarith only[t5,w0,t2,t7,w6,w4,o7,ut,lm,high.eq,q8,wax0,wax1,wax2,j6,q4,j2,f7]
         ·linarith only[t5,w0,t2,t7,w6,w4,o7,ut,lm,high.w5,q8,wax0,wax1,wax2,j6,q4,q6,q5]
      ·exfalso;linarith only[t2,t9,lm,high.eq,high.w2,j5,q7]
     ·exfalso;linarith only[t2,t7,high.w2,j8,q4,j1]
    ·linarith only[t5,w0,t3,t4,w6,w4,o7,ut,hmin,ie,lm,high.eq,q8,wax0,wax1,wax2,j5,j6]
    ·linarith only[t5,w0,t2,t3,w6,w4,o7,ut,hmin,ie,lm,high.eq,q8,wax0,wax1,wax2,j5,j6]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[t5,t6,w0,t2,t9,w6,w4,o7,o9,ut,av,hmin,lm,high.eq,high.w2,q8,wax0,wax1]
    ·linarith only[t5,t6,w0,t2,t9,w6,w4,o7,o9,ut,av,hmin,lm,high.eq,high.w2,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,w7,w4,t0,o7,ut,av,hmin,lm,la,high.eq,high.w2,q8,f5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,w7,w4,t0,o7,ut,av,cm,hmin,lm,la,high.eq,high.w2,q8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,w7,w4,t0,o7,ut,av,hmin,lm,la,high.eq,high.w2,q8,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x119gen71br14
section ProofsLocalPay71PriceProofA6463x175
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
theorem pay71PriceProofA6463x175:Rules53 .a 256 ⟨30000003000,10182116803,-29999997000,8000,20091064901,-20091056901,0,883298192,2048360083,5000,1715912579,740547820,-12875021252,1518340946,679118502,2248206590,227595565⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX;have w3:=h.limit;have w4:=h.cz;have w6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,y1⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t5,t7,w6,w4,t0,o7,h.oddLimit,re,un,yn,ezr,erz,q1,q2,j0,f8]
  ·linarith only[t5,t7,w6,t0,o7,h.oddLimit,re,un,yn,ezr,erz,q1,q2,j0,f8,y1]
  ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
   ·exfalso;linarith only[t1,t3,t4,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·linarith only[t5,t6,w0,t1,t3,w6,w4,o9,un,yn,ez,ezr,az,hz.hw,q1,q2,j1]
   ·rcases h.zeros60 with ⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩
    ·rcases h.cash67 with q7|⟨q7,q9⟩
     ·exfalso;linarith only[q4,q7]
     ·linarith only[t5,t6,w0,t1,t3,w6,w4,um,ay,ez,ezr,az,hz.hw,q1,q2,q0,q9]
    ·linarith only[t5,t6,w0,t3,t4,w6,w4,w3,ut,ay,ez,ezr,q1,q2,q0,q4,j1]
    ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
     ·exfalso;linarith only[q4,q7]
     ·exfalso;linarith only[j1,q7]
     ·linarith only[t5,t6,w0,t1,h.q.hr,w6,w4,o7,un,yn,ezr,erz,q1,q2,f4,j7,q7]
     ·rcases step53 p (351) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
       ·exfalso;linarith only[t1,t3,t4,w3,hz.hw,q1,q7,q3,q6]
       ·linarith only[t5,t6,w0,t1,t3,w6,w4,o9,ut,ay,ez,erz,az,q1,q2,q4,q6]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (42) with q5|q5
        ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,ut,ay,ez,erz,q1,q2,q4,q7,q5]
        ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,ut,ez,hz.hw,q1,q2,q4,q7,q6,q5]
       ·linarith only[t5,t6,w0,t1,w6,w4,o9,ut,ay,ez,erz,az,q1,q2,q4,q3,q6]
     ·linarith only[t5,t6,w0,t1,t3,w6,w4,w3,o7,un,ay,ez,ezr,q1,q2,q7,q9]
     ·linarith only[t5,t6,w0,t1,t3,t4,w6,w4,ut,ay,erz,az,q1,q2,q4,f4,q7]
     ·linarith only[t5,t6,w0,t1,t3,t4,h.q.hr,w6,w4,w3,ut,ay,erz,q1,q2,q4,q7]
     ·linarith only[t5,t6,w0,t1,t3,t4,h.q.hr,w6,w4,w3,ut,ay,hz.hw,q1,q2,q4,q7]
    ·linarith only[t5,t6,w0,t3,t4,w6,w4,w3,o7,un,ay,ez,ezr,q1,q2,q0,j7]
    ·linarith only[t5,t6,w0,t3,t4,w6,w4,ut,ay,ez,erz,az,q1,q2,q4,f4,j7]
    ·linarith only[t5,t6,w0,t3,t4,w6,w4,w3,ut,ay,ez,ezr,q1,q2,q0,q4,j7]
    ·linarith only[t5,t6,w0,t3,t4,w6,w4,w3,ut,ay,ez,ezr,q1,q2,q0,q4,j7]
  ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
   ·exfalso;linarith only[t1,t3,t4,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·linarith only[t5,t6,w0,t1,t3,w6,o9,un,yn,ez,ezr,az,hz.hw,q1,q2,j0,j1]
   ·linarith only[t5,t6,w0,t1,t3,w6,um,ut,ay,ez,ezr,az,hz.hw,q1,q2,j0,q0]
  ·linarith only[t5,t6,w0,t1,t3,w6,w4,o9,yn,ay,rb,ez,ezr,az,hz.hw,q1,q2]
  ·linarith only[t5,t6,t7,w6,w4,t0,um,ut,uv,av,uk,ay,ez,kwz,q1,q2,j0]
  ·rcases h.fix with q0|⟨q0,j5,j8⟩
   ·rcases h.neg hz with q4|⟨q4,j1⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q7|q7
     ·exfalso;linarith only[t3,ez,kwz,q1,q7]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·linarith only[t5,t6,w0,t1,t7,w6,h.so,t0,ut,yn,q1,q2,j0,q0,q7,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[t5,t6,w0,t7,w6,t0,o7,yn,q1,q2,j0,q4,q3,f1,f6,ve]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q7|q7
     ·exfalso;linarith only[h.q.he.2,t3,q1,j1,q7]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·linarith only[t5,t6,w0,t1,t7,w6,t0,ut,yn,kwz,q2,j0,q0,q4,q7,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       rcases splitGap53 h.q.hp (by decide) (32) with q6|q6
       ·exfalso;linarith only[q1,j1,q3,ve,q6]
       ·linarith only[t5,t6,w0,t1,t7,w6,t0,o7,yn,q1,q2,j0,q4,q3,f6,q6]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·exfalso;linarith only[q0,q4]
    ·rcases h.uCases with q7|⟨q7,q9,j9,j3,g9⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·exfalso;linarith only[t3,ez,kwz,q1,q3]
      ·linarith only[t5,t6,w0,t1,t7,w6,h.so,t0,yn,q1,q2,j0,q0,j5,q7,q3]
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·exfalso;linarith only[t3,ez,kwz,q1,q3]
      ·linarith only[t5,t6,w0,h.q.he.2,t7,w6,t0,uk,ay,q1,q2,j0,j5,j1,q7,j9,q3]
  ·linarith only[t5,t6,w0,t7,w6,w4,t0,um,ut,uv,av,uk,ay,ez,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t2:=h.q.he.2;have t4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[h.q.hL,h.q.hX,t2,h.q.hi,t4,h.q.hK,h.bi,h.cz,t0,o7,uv,yn,cm,gr,her,q2]
  ·linarith only[h.q.hL,h.q.hX,t2,h.q.hi,t4,h.bi,h.so,h.cz,t0,o7,uv,yn,cm,gr,her,q1,j0]
  ·linarith only[h.q.hX,t2,h.q.hi,t4,h.bi,h.so,h.cz,t0,o7,uv,yn,cm,gr,her,q1,q2,j0]
  ·linarith only[h.q.hL,h.q.hX,t2,h.q.hv.1,t4,h.bi,h.cz,h.pay.floor,um,ut,av,ay,cm,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t0:=h.pay.pos;have t2:=h.q.he.2;have t4:=h.q.hv.2;have t5:=h.q.hc;have w4:=h.cz;have w6:=h.bi;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t4,w6,w8,w4,t0,o7,un,av,yn,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t5,t2,t4,w6,w8,w4,t0,o7,ut,uv,yn,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t4,w6,w8,w4,t0,o7,un,av,yn,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t2,t4,w6,w8,w4,t0,o7,ut,uv,yn,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,t2,t4,w6,w8,w4,t0,o7,un,av,yn,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t5,t2,t4,w6,w8,w4,t0,o7,ut,uv,yn,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,j5,j8,j6,f9,g6⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·linarith only[t5,w6,w8,w4,t0,h.oddLimit,re,ut,ue,yn,hk,q8,wax0,wax1,wax2,q0,q4]
     ·rcases h.uCases with q7|⟨q7,q9,j9,j3,g9⟩
      ·linarith only[t5,h.q.hr,h.q.hs,w6,w4,t0,re,ue,yn,hk,q8,wax0,wax1,wax2,q0,q4,q7]
      ·linarith only[t5,t2,t4,w6,w4,t0,uk,ur,ay,hk,q8,wax0,wax1,wax2,q0,j1,q7,j9]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
     ·exfalso;linarith only[t2,vr,q4]
     ·linarith only[t5,h.q.hi,w6,w4,t0,o7,yn,ie,hk,hs,q8,wax0,wax1,wax2,q0,g6,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t2,t4,w6,w8,w4,t0,o7,un,av,yn,cm,hk,hs,hX,lmu,xmu,q8,y,q0]
   ·rcases nearDiv53 nuq with q4|⟨q4,j1⟩
    ·linarith only[t2,t4,w6,w8,w4,t0,o7,ut,uv,yn,cm,hk,lmu,xmu,q8,y,q0,q4]
    ·rcases h.bucket hg with q7|⟨q7,q9⟩|⟨q7,q9⟩|⟨q7,q9⟩
     ·exfalso;linarith only[q8,q7]
     ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
      ·rcases h.cash67 with q6|⟨q6,f2⟩
       ·linarith only[w6,w8,w4,t0,h.oddLimit,re,ut,ue,yn,hk,xmu,q8,y,q4,j1,q9,q3,q6]
       ·rcases h.uCases with q5|⟨q5,f3,y5,y9,y6⟩
        ·linarith only[h.q.hr,h.q.hs,w6,w4,t0,re,ue,yn,hk,xmu,q8,y,q4,j1,q9,q3,q6,q5]
        ·linarith only[t2,t4,w6,w4,t0,uk,ur,ay,hk,xmu,q8,y,q4,j1,q9,q3,f2,q5,y5]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·exfalso;linarith only[t2,vr,q6]
       ·linarith only[h.q.hi,w6,w4,t0,o7,yn,ie,hk,hs,xmu,q8,y,q4,j1,q9,q3,f6,q6]
     ·linarith only[t2,h.q.hi,w6,w8,w4,t0,ut,uv,av,ue,ay,hk,rv,xmu,y,q4,j1,q7,q9]
     ·linarith only[t2,h.q.hi,w6,w8,w4,t0,ut,uv,av,ue,ay,hk,rv,xmu,y,q4,j1,q7,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t0:=h.pay.pos;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t9:=h.q.ha;have w0:=h.q.hX;have w4:=h.cz;have w6:=h.bi;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f5⟩|⟨q8,f5⟩|⟨q8,f5⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t3,t4,t9,h.b0,w8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t3,t4,t9,h.b0,w8,hg,hw,high.eq,wax0]
   ·linarith only[t5,w0,t2,t3,t4,w8,w4,t0,ut,av,yn,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (115) with q0|q0
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases step53 r (230) with q7|q7
      ·linarith only[t5,t6,w0,t2,t3,t4,t9,w4,t0,ut,av,yn,hg,la,high.eq,wax0,wax1,q7]
      ·rcases h.uCases with q3|⟨q3,j4,f0,f1,g0⟩
       ·linarith only[t5,t6,w0,t2,t7,w6,w4,t0,o7,yn,ay,high.eq,q8,wax0,wax1,q4,q7,q3]
       ·exfalso;linarith only[t2,t3,t4,h.b0,w8,hg,high.eq,wax0,q0,f0]
     ·exfalso;linarith only[t2,hg,high.eq,wax0,q0,j1,j7]
    ·linarith only[t5,t6,w0,t7,w6,w4,t0,o7,o9,un,uv,ay,ie,high.eq,q8,wax0,wax1,q0]
   ·linarith only[t5,t2,t7,w6,w8,w4,t0,un,ut,uv,av,yn,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (180) with q0|q0
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases step53 r (179) with q7|q7
      ·linarith only[t5,t6,t2,t9,w6,w4,t0,ut,av,yn,hg,la,high.eq,wax0,wax1,wax2,q4,q7]
      ·linarith only[t5,t6,t2,t7,w6,w8,w4,t0,ut,av,ay,high.eq,q8,wax0,wax1,wax2,q4,q7]
     ·exfalso;linarith only[hg,high.eq,wax0,q0,j1,j7]
    ·linarith only[t5,t6,t2,t7,t4,w6,w4,t0,o7,uv,yn,ay,high.eq,q8,wax0,wax1,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6,f9⟩|⟨q0,j5,j8,j6,f9⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exfalso;linarith only[q0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (84) with q7|q7
      ·exfalso;linarith only[t2,t3,t4,t9,hg,lm,q7]
      ·rcases h.uCases with q3|⟨q3,j4,f0,f1,g0⟩
       ·rcases step53 T (355) with q6|q6
        ·rcases h.vCases with q5|⟨q5,f3,y5,y9,y6,o1⟩
         ·rcases step53 p (271) with j2|j2
          ·rcases step53 k (212) with f7|f7
           ·exfalso;linarith only[t3,t4,ie,lm,high.eq,q8,wax0,f7]
           ·linarith only[t5,w0,t2,w6,w4,o9,ay,high.eq,q8,wax0,wax1,wax2,j1,q3,q6,q5,j2,f7]
          ·rcases splitGap53 h.modT (by decide) (88) with f7|f7
           ·rcases step53 a (0) with g3|g3
            ·rcases splitGap53 h.modT (by decide) (87) with g8|g8
             ·linarith only[t5,w0,t3,w6,w4,o9,yn,lm,high.eq,high.w2,q8,wax0,wax1,wax2,j1,q3,g3,g8]
             ·linarith only[t5,w0,t3,w6,w4,o9,yn,ie,high.eq,q8,wax0,wax1,wax2,j1,q7,q3,g3,g8]
            ·rcases step53 e (0) with g8|g8
             ·linarith only[t5,w0,t3,w6,w4,o9,yn,ie,lm,high.eq,q8,wax0,wax1,wax2,j1,q3,g3,g8]
             ·rcases step53 p (283) with o4|o4
              ·rcases step53 a (1) with y3|y3
               ·exfalso;linarith only[un,lm,high.eq,q8,wax0,j1,q7,f7,g8,o4,y3]
               ·linarith only[t5,w0,t4,w6,w4,ay,lm,high.eq,q8,wax0,wax1,wax2,j1,q3,q5,f7,g8,y3]
              ·rcases step53 k (212) with y3|y3
               ·exfalso;linarith only[t3,t4,ie,lm,high.eq,q8,wax0,y3]
               ·rcases step53 b (0) with o0|o0
                ·linarith only[t5,w0,w4,o9,yn,lm,high.eq,q8,wax0,wax1,wax2,j1,q3,q5,f7,g3,g8,o0]
                ·linarith only[t5,w0,t2,w6,w4,ay,high.eq,q8,wax0,wax1,wax2,j1,q7,q3,q5,f7,y3,o0]
           ·exfalso;linarith only[un,q6,f7]
         ·exfalso;linarith only[q0,y6]
        ·rcases step53 k (212) with q5|q5
         ·exfalso;linarith only[t3,t4,ie,lm,high.eq,q8,wax0,q5]
         ·rcases h.vCases with j2|⟨j2,g1,o5,o6,o2,o3⟩
          ·rcases step53 b (0) with f7|f7
           ·linarith only[t5,w0,t2,w4,o9,ay,high.eq,q8,wax0,wax1,wax2,j1,q7,q3,q6,q5,j2,f7]
           ·rcases step53 T (359) with g3|g3
            ·rcases splitGap53 h.modT (by decide) (89) with g8|g8
             ·linarith only[t5,w0,t2,w6,w4,ay,high.eq,q8,wax0,wax1,wax2,j1,q7,q3,q5,j2,f7,g8]
             ·exfalso;linarith only[un,g3,g8]
            ·linarith only[t5,w0,t3,t4,w6,w4,o9,ay,ie,high.eq,q8,wax0,wax1,wax2,q7,q3,q5,g3]
          ·exfalso;linarith only[q6,o2]
       ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
        ·exfalso;linarith only[t2,t3,t4,hg,lm,f0,q6]
        ·linarith only[t5,w0,t3,t4,w6,w4,o9,um,ay,ie,high.eq,high.w5,q8,wax0,wax1,wax2,j1,q6]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q4|q4
     ·exfalso;linarith only[t2,t3,t4,t9,hg,lm,q4]
     ·rcases step53 p (798) with q7|q7
      ·linarith only[t5,w0,t3,t4,w6,w4,ut,ay,ie,high.eq,q8,wax0,wax1,wax2,q0,j8,j6,q7]
      ·rcases h.vCases with q3|⟨q3,j4,f0,f1,g0,f6⟩
       ·rcases step53 a (0) with q6|q6
        ·linarith only[t5,w0,t3,w6,w4,ut,yn,ie,high.eq,high.w2,q8,wax0,wax1,wax2,q0,j6,q4,q6]
        ·linarith only[t5,w0,t2,t4,w6,w4,ut,yn,hg,high.eq,wax0,wax1,wax2,q0,j8,q7,q3,q6]
       ·linarith only[t5,w0,t2,t4,w6,w4,o7,yn,high.eq,high.w2,q8,wax0,wax1,wax2,j6,q3,j4,f6]
    ·rcases h.vCases with q4|⟨q4,j1,f4,j7,g2,g5⟩
     ·rcases h.highCash64 high with ⟨q7,q9⟩|q7|⟨q7,q9,j9,j3⟩|⟨q7,q9,j9,j3⟩
      ·exfalso;linarith only[q0,q7]
      ·linarith only[t5,w0,t2,w6,w4,ut,yn,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6,q4,q7]
      ·linarith only[t5,w0,t2,w6,w4,ut,ay,high.eq,q8,wax0,wax1,wax2,q0,j5,q4,q9,j9,j3]
      ·rcases splitGap53 h.q.hp (by decide) (104) with q3|q3
       ·rcases step53 k (220) with q6|q6
        ·rcases step53 b (0) with q5|q5
         ·rcases step53 i (0) with j2|j2
          ·linarith only[t5,w0,t2,w4,ut,ay,high.eq,high.w5,q8,wax0,wax1,wax2,q0,q4,j3,q6,q5,j2]
          ·exfalso;linarith only[t2,j5,q4,j2]
         ·exfalso;linarith only[t2,w6,j5,q4,q5]
        ·rcases step53 p (324) with q5|q5
         ·linarith only[t5,w0,t2,w6,w4,ut,ay,hg,high.eq,wax0,wax1,wax2,q0,q4,j3,q3,q6,q5]
         ·rcases step53 a (68) with j2|j2
          ·linarith only[t5,w0,t2,t7,w6,w4,ut,ay,high.eq,q8,wax0,wax1,wax2,q0,q4,j3,q6,j2]
          ·linarith only[t5,w0,t2,w6,w4,ut,ay,hg,high.eq,high.w5,wax0,wax1,wax2,q0,q4,q6,q5,j2]
       ·rcases step53 b (0) with q6|q6
        ·linarith only[t5,w0,t2,w4,o9,ut,ay,high.eq,high.w5,q8,wax0,wax1,wax2,q0,j5,q4,q3,q6]
        ·exfalso;linarith only[t2,w6,j5,q4,q6]
     ·exfalso;linarith only[t2,t7,high.w2,j8,q4,j1]
    ·linarith only[t5,w0,t3,t4,w6,w4,ut,ay,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
    ·linarith only[t5,w0,t3,t4,w6,w4,ut,ay,ie,lm,high.eq,q8,wax0,wax1,wax2,q0,j5,j6]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6⟩|⟨q0,j5,j8,j6,f9⟩|⟨q0,j5,j8,j6,f9⟩
     ·linarith only[t5,t6,w0,t2,t3,t4,t9,w6,w4,o9,av,yn,lm,high.eq,q8,wax0,wax1,j5]
     ·linarith only[t5,t6,w0,t2,t3,t4,w6,w4,ut,yn,high.eq,high.w2,q8,wax0,wax1,q0,j8,j6]
     ·linarith only[t5,t6,w0,t2,w6,w4,o9,ut,ay,ie,high.eq,high.w5,q8,wax0,wax1,q0,j5,j6]
     ·linarith only[t5,t6,w0,t3,t4,w6,w4,ut,ay,ie,lm,high.eq,q8,wax0,wax1,q0,j5,j6]
     ·linarith only[t5,t6,w0,t2,t3,w6,w4,ut,ay,ie,lm,high.eq,q8,wax0,wax1,q0,j5,j6]
    ·linarith only[t5,t6,w0,t2,t3,t4,t9,w6,w4,o9,ut,av,yn,lm,high.eq,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q8 with q0|⟨q0,j5⟩|q0
   ·linarith only[t6,w0,t2,t7,w6,w8,w4,t0,un,ut,uv,av,yn,high.eq,q8,f5,y,q0]
   ·linarith only[w0,t2,t7,w6,w8,w4,t0,o7,un,uv,av,yn,high.eq,q8,f5,y,q0,j5]
   ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7⟩|⟨q4,j1,f4,j7,g2⟩|⟨q4,j1,f4,j7,g2⟩
    ·linarith only[t6,w0,t2,t3,t4,w6,w4,o9,av,yn,ya,lm,high.eq,q8,f5,y,q0,j1]
    ·linarith only[t6,w0,t2,t3,t4,w6,w4,ut,yn,high.eq,high.w2,q8,f5,y,q0,q4,f4,j7]
    ·linarith only[t6,w0,t2,t4,w6,w4,o9,ut,ay,high.eq,high.w5,q8,f5,y,q0,q4,j1,j7]
    ·linarith only[t6,w0,t3,t4,w6,w4,ut,ay,ie,lm,high.eq,q8,f5,y,q0,q4,j1,j7]
    ·linarith only[t6,w0,t2,t3,w6,w4,ut,ay,ie,lm,high.eq,q8,f5,y,q0,q4,j1,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q8 with q0|⟨q0,j5,j8⟩|q0
   ·linarith only[t6,w0,t2,t7,w6,w8,w4,t0,un,ut,uv,av,yn,high.eq,q8,f5,y,q0]
   ·linarith only[t2,t7,w6,w4,t0,o7,ut,av,yn,la,high.eq,high.w2,q8,f5,y,q0,j5,j8]
   ·linarith only[t6,w0,t2,t3,t4,t9,w6,w4,o9,ut,av,yn,lm,high.eq,q8,f5,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t6,w0,t2,t7,w6,w4,t0,o7,ut,av,yn,lm,la,high.eq,high.w2,q8,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA6463x175
