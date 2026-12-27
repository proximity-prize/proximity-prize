import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofP6463x154tr1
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
theorem pay72PriceProofP6463x154tr1:Rules53 .p 64 ⟨35492648271,35492648271,-39999997000,7756817757,21045173923,-28801991280,-8235888183,0,2717623603,35823749290,640464282,922047909,-9110958244,10,205638332,711669239,1025566233⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j6,f6⟩|⟨q2,q1,j6,f6,g7⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·linarith only[t9,w1,w9,t4,t1,un,ue,ezr,erz,kwz,q2,q1,j6,f6]
  ·linarith only[t9,w1,t4,t1,un,ue,ezr,erz,kwz,q2,q1,j6,f6,g7]
  ·rcases h.fix with q0|⟨q0,j1,j7⟩
   ·rcases h.noGPay with q6|⟨q6,j0⟩|q6
    ·linarith only[t9,w0,w6,t5,t7,t8,w9,t4,ut,erz,az,q2,q1,q0,q6]
    ·exfalso;linarith only[q0,q6]
    ·rcases h.zeros60 with ⟨q8,j4⟩|⟨q8,j4⟩|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩
     ·exfalso;linarith only[q0,q8]
     ·linarith only[t9,w0,w6,w1,w9,w8,t1,un,uv,ez,ezr,q2,q1,q6,j4]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f8⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[j4,q5]
      ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,f4,j2,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5]
      ·linarith only[t9,w0,w6,t5,w3,w9,w8,ut,ezr,erz,q2,q1,q0,q5,f8]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,f4,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5]
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[j4,q5]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,w3,w9,ut,erz,hz.hw,q2,q1,q0,j2,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,f7,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5,q3,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q4]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5,q3,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·linarith only[t9,w0,w6,w1,t7,w9,t1,un,ezr,erz,q2,q1,j2,q5,q4]
       ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q5,f7]
       ·linarith only[t9,w0,w6,t7,w3,w9,ut,erz,hz.hw,q2,q1,q0,j2,q5,q4]
       ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q5,q4]
       ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,f4,q5,q4]
     ·linarith only[t9,w0,w6,t7,t8,w3,w9,ut,ez,erz,q2,q1,q0,f4,j2]
     ·rcases h.vCases with q5|⟨q5,f8,g8,g9,y2,y0⟩
      ·rcases h.neg hz with q4|⟨q4,f7⟩
       ·rcases h.zero67 with q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,g0⟩|q9|q9|q9
         ·exfalso;linarith only[q0,q9]
         ·exfalso;linarith only[j4,q9]
         ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q3,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
         ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,q2,q1,q0,q5,q9,g0]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
        ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,g0⟩|q9|q9|q9
         ·exfalso;linarith only[q0,q9]
         ·exfalso;linarith only[j4,q9]
         ·linarith only[t9,w0,w6,w3,w9,ut,erz,hz.hw,q2,q1,q0,q5,q3,f3,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
         ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,q2,q1,q0,q5,q9,g0]
         ·linarith only[t9,w0,w6,w3,w9,ut,ez,erz,hz.hw,q2,q1,q0,j2,q5,q9]
         ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,hz.hw,q2,q1,q0,q5,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
        ·linarith only[t9,w0,w6,w3,w9,ut,ez,erz,hz.hw,q2,q1,q0,j2,q5,q3]
        ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,g0⟩|q9|q9|q9
         ·exfalso;linarith only[q0,q9]
         ·exfalso;linarith only[j4,q9]
         ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q3,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
         ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,hz.hw,q2,q1,q0,q5,g0]
         ·linarith only[t9,w0,w6,w3,w9,ut,ez,erz,hz.hw,q2,q1,q0,j2,q5,q9]
         ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,hz.hw,q2,q1,q0,q5,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
        ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,g0⟩|q9|q9|q9
         ·exfalso;linarith only[q0,q9]
         ·exfalso;linarith only[j4,q9]
         ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q3,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,g0]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
         ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q9]
       ·rcases h.zero67 with q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,w1,w3,w9,w8,re,ut,q2,q1,q0,q5,q4,q3]
        ·linarith only[t9,w0,w6,w3,w9,w8,t1,re,un,ue,q2,q1,q5,q4,f3]
        ·linarith only[t9,w0,w6,w1,w3,h.q.ha,w9,t1,ut,ue,q2,q1,q5,q4,q3]
        ·linarith only[t9,w0,w6,w1,w3,w9,w8,t1,un,ue,q2,q1,q5,q4,q3]
        ·linarith only[t9,w0,w6,w1,w3,w9,w8,t1,un,ue,q2,q1,q5,q4,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       linarith only[t9,w0,w6,w1,w9,t1,q2,q1,q6,j2,q5,f8,y0,ve,vr]
     ·rcases h.vCases with q5|⟨q5,f8,g8,g9,y2,y0⟩
      ·rcases h.zero67 with q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,w3,w9,ut,erz,hz.hw,q2,q1,q0,j2,q5,f7,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,hz.hw,q2,q1,q0,q5,f3]
        ·linarith only[t9,w0,w6,w3,w9,ut,ez,erz,hz.hw,q2,q1,q0,j2,q5,q3]
        ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,hz.hw,q2,q1,q0,q5,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
       ·linarith only[t9,w0,w6,w3,w9,ut,ez,erz,hz.hw,q2,q1,q0,j2,q5,q4]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,w3,w9,ut,erz,hz.hw,q2,q1,q0,j2,q5,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,hz.hw,q2,q1,q0,q5,f3]
        ·linarith only[t9,w0,w6,w3,w9,ut,ez,erz,hz.hw,q2,q1,q0,j2,q5,q3]
        ·linarith only[t9,w0,w6,w3,w9,w8,ut,ez,erz,hz.hw,q2,q1,q0,q5,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       linarith only[t9,w0,w6,w1,w9,t1,q2,q1,j2,q5,f8,y0,ve,vr,vw]
   ·rcases h.cash67 with q6|⟨q6,j0⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t9,w0,w6,t7,h.q.ha,w9,t3,un,ez,ezr,erz,hz.hw,q2,q1,j0]
  ·linarith only[t9,w0,w6,t5,t7,t8,w3,t3,av,rb,ezr,erz,q2,q1,j6]
  ·rcases h.fix with q0|⟨q0,j1,j7⟩
   ·rcases h.zeros60 with ⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t9,w0,w6,w1,w9,w8,ut,uv,rb,ez,ezr,q2,q1,q0,j0]
    ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,j8]
    ·linarith only[t9,w0,w6,h.q.he.2,w1,t7,w9,w8,t1,un,ezr,erz,q2,q1,j8]
    ·linarith only[t9,w0,w6,t7,t8,w3,w9,ut,ez,erz,q2,q1,q0,f1,j8]
    ·linarith only[t9,w0,w6,w1,w9,w8,t1,un,uv,rb,ez,ezr,q2,q1,j8]
    ·linarith only[t9,w0,w6,w1,w9,w8,t1,un,uv,ez,ezr,erz,q2,q1,j8]
   ·rcases h.cash67 with q6|⟨q6,j0⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t9,w0,w6,t7,h.q.ha,w9,t3,un,ez,ezr,erz,hz.hw,q2,q1,j0]
  ·linarith only[t9,w0,w1,w9,t4,ut,uv,uk,ez,kz,kwz,q2,q1,j6]
  ·linarith only[t9,w0,w6,w1,t4,ut,uv,uk,ez,kz,kwz,q2,q1,j6]
  ·linarith only[t9,w0,w6,w1,w9,t4,ut,uv,uk,ez,kz,kwz,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have w1:=h.q.hi;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,w6,w1,h.q.hv.2,h.b0,h.so,h.cz,t4,t1,uv,uk,cm,hg,ie,q1,q0]
   ·linarith only[h.q.hL,w6,h.q.he.1,w1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,t1,av,cm,hg,q2,q1,q0]
  ·linarith only[h.q.hL,w6,w1,h.b0,h.so,h.cz,t4,um,ut,cm,hg,ie,gr,her,q1,j6]
  ·rcases hf with q0|q0
   ·linarith only[w6,w1,h.b0,h.so,h.cz,t4,t1,ut,uv,cm,hg,ie,q2,q1,j6,q0]
   ·linarith only[w6,h.q.he.1,w1,h.q.ha,h.b0,h.cz,t4,t1,av,cm,hg,ie,ef,q2,q1,j6,q0]
  ·linarith only[h.q.hL,w6,h.q.he.2,w1,h.cz,t1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t9:=h.q.hc;have w1:=h.q.hi;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,t1,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,t1,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,t1,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t9,t5,w1,w9,t4,t1,uk,ur,ie,hs,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t5,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,cm,hs,hL,hX,xmu,q7,y,q0]
   ·linarith only[w1,m1,m2,w9,t4,t1,ut,ur,cm,ie,hs,rv,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f5⟩|⟨q7,f5⟩|⟨q7,f5⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t7,m1,m2,w9,t4,t1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t5,w1,t7,m1,m2,w9,t4,t1,av,hg,la,high.eq,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
    ·rcases step53 k (37) with q6|q6
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q6]
     ·rcases step53 i (0) with q8|q8
      ·exfalso;linarith only[t6,t7,w4,m1,hg,la,high.eq,wax0,q0,q8]
      ·linarith only[t9,t8,w4,w9,t4,ut,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,q6,q8]
    ·rcases h.uCases with q6|⟨q6,j0,f1,j8,g5⟩
     ·rcases h.highCash64 high with ⟨q8,j4⟩|q8|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·exfalso;linarith only[q6,q8,q5]
       ·linarith only[t9,t5,w1,m1,m2,w9,t4,ie,q7,wax0,wax1,wax2,wax3,q0,q6,q5]
      ·linarith only[t9,t5,w1,w9,t4,t1,ie,high.eq,q7,wax0,wax1,wax2,wax3,q0,q6,q8]
      ·linarith only[t9,t5,w1,m1,m2,w9,t4,t1,hg,ie,high.eq,wax0,wax1,wax2,wax3,q6,j4]
      ·linarith only[t9,t6,t7,t8,m1,m2,w9,t1,t3,hg,high.eq,wax0,wax1,wax2,wax3,q6,f4]
     ·linarith only[t9,t5,w1,m1,m2,w9,t4,um,uv,hg,high.eq,wax0,wax1,wax2,wax3,j0,f1]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q6|q6
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q6]
     ·rcases h.uCases with q8|⟨q8,j4,f4,j2,y1⟩
      ·rcases h.vCases with q5|⟨q5,f8,g8,g9,y2,y0⟩
       ·linarith only[t9,w0,w1,m1,w9,t4,t1,hg,la,high.eq,wax0,wax1,wax2,q0,q6,q8,q5]
       ·exfalso;linarith only[t6,hg,high.eq,wax0,q0,f8,g9]
      ·exfalso;linarith only[t6,t7,t8,m1,m2,hg,high.eq,wax0,q0,f4]
    ·rcases h.uCases with q6|⟨q6,j0,f1,j8,g5⟩
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,t1,ie,q7,wax0,wax1,wax2,q0,q6]
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,um,uv,hg,high.eq,wax0,wax1,wax2,j0,f1]
   ·rcases h.vCases with q0|⟨q0,j1,j7,j3,f9,y4⟩
    ·rcases h.mains60 high with ⟨q6,j0⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8,g5⟩|⟨q6,j0,f1,j8,g5⟩
     ·rcases h.cash67 with q8|⟨q8,j4⟩
      ·exfalso;linarith only[q6,q8]
      ·linarith only[t9,w6,t5,w9,t3,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j4]
     ·linarith only[t9,w6,t5,w1,t7,w9,ut,high.eq,high.w2,q7,wax0,wax1,wax2,q6,j0,j8]
     ·linarith only[t9,w6,w1,w4,w9,ut,lm,high.eq,q7,wax0,wax1,wax2,q0,q6,j0,j8]
     ·linarith only[t9,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q6,j0,j8]
     ·linarith only[t9,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q6,j0,j8]
    ·linarith only[t9,w6,w1,w9,t1,t3,ie,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j1,y4]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3,f9⟩|⟨q0,j1,j7,j3,f9⟩
     ·rcases h.cash67 with q6|⟨q6,j0⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases h.vCases with q8|⟨q8,j4,f4,j2,y1,y6⟩
       ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
        ·rcases splitGap53 h.modT (by decide) (55) with q4|q4
         ·rcases step53 r (42) with q3|q3
          ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q3]
          ·rcases h.uCases with q9|⟨q9,g0,g2,y3,g6⟩
           ·rcases splitGap53 h.modT (by decide) (54) with j5|j5
            ·rcases step53 p (194) with j9|j9
             ·rcases step53 k (69) with f0|f0
              ·linarith only[t9,w0,w6,w9,lm,high.eq,q7,wax0,wax1,j0,q8,q5,q3,q9,j5,f0]
              ·exfalso;linarith only[t6,w1,un,high.eq,q7,eq7,j0,q5,j5,j9,f0]
             ·rcases step53 k (69) with f0|f0
              ·linarith only[t9,w0,w6,w9,lm,high.eq,q7,wax0,wax1,j0,q8,q5,q3,q9,j9,f0]
              ·linarith only[t9,w0,w6,w1,w4,w9,q7,wax1,eq7,j0,q8,q5,q3,q9,j5,f0]
            ·rcases step53 k (69) with j9|j9
             ·rcases step53 i (0) with f0|f0
              ·exfalso;linarith only[lm,high.eq,q7,wax0,q5,q3,j9,f0]
              ·linarith only[t9,w0,w6,w9,ie,lm,high.eq,q7,wax0,wax1,j0,q8,q4,q3,q9,f0]
             ·linarith only[t9,w0,w6,w1,w4,w9,q7,wax1,eq7,j0,q8,q5,q4,q3,q9,j9]
           ·exfalso;linarith only[t6,t7,t8,hg,lm,q5,g2]
         ·rcases step53 r (42) with q3|q3
          ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q3]
          ·rcases h.uCases with q9|⟨q9,g0,g2,y3,g6⟩
           ·rcases step53 p (158) with j5|j5
            ·rcases step53 i (0) with j9|j9
             ·exfalso;linarith only[t3,high.eq,high.w5,q7,wax0,q5,q3,j5,j9]
             ·rcases step53 T (227) with f0|f0
              ·rcases step53 p (143) with f2|f2
               ·exfalso;linarith only[t7,un,ie,lm,high.eq,q7,wax0,j0,q5,q3,f0,f2]
               ·rcases step53 k (68) with g1|g1
                ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q7,wax0,g1]
                ·exfalso;linarith only[t6,un,high.eq,q7,eq7,j0,q5,j5,j9,f0,g1]
              ·rcases step53 k (68) with f2|f2
               ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q7,wax0,f2]
               ·rcases step53 T (231) with g1|g1
                ·rcases splitGap53 h.modT (by decide) (57) with g3|g3
                 ·linarith only[t9,w0,w6,w9,ie,high.eq,q7,wax1,eq7,j0,q8,q3,q9,j9,f2,g3]
                 ·exfalso;linarith only[un,g1,g3]
                ·linarith only[t9,w0,w6,w9,t3,ie,high.eq,q7,wax1,eq7,q8,q3,q9,j9,f2,g1]
            ·rcases step53 i (0) with j9|j9
             ·rcases step53 k (69) with f0|f0
              ·exfalso;linarith only[lm,high.eq,q7,wax0,q5,q3,j9,f0]
              ·linarith only[t9,w0,w6,w1,w4,w9,t3,q7,wax1,eq7,q8,q5,q4,q3,q9,f0]
             ·rcases step53 k (68) with f0|f0
              ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q7,wax0,f0]
              ·linarith only[t9,w0,w6,w9,ie,high.eq,q7,wax1,eq7,j0,q8,q3,q9,j5,j9,f0]
           ·exfalso;linarith only[t6,t7,t8,hg,lm,q5,g2]
        ·rcases h.uCases with q4|⟨q4,f7,y8,y9,o0⟩
         ·rcases step53 p (176) with q3|q3
          ·rcases step53 T (212) with q9|q9
           ·rcases step53 k (69) with j5|j5
            ·exfalso;linarith only[t7,un,ie,lm,high.eq,high.w5,q7,wax0,j0,q3,q9,j5]
            ·linarith only[t9,w0,w6,w9,t3,ie,high.eq,q7,wax1,eq7,j0,q8,q4,q3,q9,j5]
           ·rcases step53 k (69) with j5|j5
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j9|j9
             ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q7,wax0,q5,j5,j9]
             ·rcases splitGap53 h.modT (by decide) (54) with f0|f0
              ·rcases step53 r (44) with f2|f2
               ·exfalso;linarith only[t7,ya,hg,ie,lm,q5,j9,f2]
               ·linarith only[t9,w0,w6,t7,w9,ie,high.eq,high.w5,q7,wax0,wax1,j0,q4,j5,f0,f2]
              ·rcases step53 r (44) with f2|f2
               ·exfalso;linarith only[t7,ya,hg,ie,lm,q5,j9,f2]
               ·linarith only[t9,w0,w6,w9,t3,ie,high.eq,high.w5,q7,wax0,wax1,j0,q8,q4,j5,f2]
            ·linarith only[t9,w0,w6,w9,t3,ie,high.eq,q7,wax1,eq7,j0,q8,q5,q4,q3,j5]
          ·rcases step53 k (69) with q9|q9
           ·linarith only[t9,w0,w6,t7,w9,ie,high.eq,high.w5,q7,wax0,wax1,j0,q5,q4,q3,q9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
            ·linarith only[t9,w0,w6,t5,w1,w9,t3,ay,high.eq,q7,wax0,wax1,j0,q8,q5,q4,j5]
            ·rcases step53 T (219) with j9|j9
             ·linarith only[t9,w0,w6,t5,w1,w9,high.eq,q7,wax1,eq7,j0,q8,q5,q4,q9,j9]
             ·linarith only[t9,w0,w6,t5,w1,w9,t3,high.eq,q7,wax1,eq7,q8,q5,q4,q9,j9]
         ·rcases step53 k (69) with q3|q3
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
           ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q7,wax0,q5,q3,q9]
           ·rcases step53 r (44) with j5|j5
            ·exfalso;linarith only[t7,ya,hg,ie,lm,q5,q9,j5]
            ·rcases step53 e (0) with j9|j9
             ·exfalso;linarith only[t7,ie,high.w5,q7,wax0,q3,j5,j9]
             ·linarith only[t9,w0,w6,w9,t3,um,high.eq,high.w5,q7,wax0,wax1,j0,q8,q3,j5,j9]
          ·rcases step53 r (44) with q9|q9
           ·exfalso;linarith only[hg,high.eq,eq7,y8,q3,q9]
           ·rcases splitGap53 h.q.hp (by decide) (22) with j5|j5
            ·linarith only[t9,w0,w6,w1,w9,t3,um,high.eq,q7,wax1,eq7,j0,q8,q3,q9,j5]
            ·linarith only[t9,w0,w6,t5,w1,w9,t3,um,high.eq,q7,wax1,eq7,j0,q8,q3,j5]
       ·exfalso;linarith only[q0,y1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
      ·rcases step53 r (42) with q8|q8
       ·exfalso;linarith only[t7,t8,w4,hg,lm,high.eq,j1,q8]
       ·rcases h.vCases with q5|⟨q5,f8,g8,g9,y2,y0⟩
        ·rcases step53 p (478) with q4|q4
         ·exfalso;linarith only[t6,t7,t8,high.eq,q7,wax0,j1,j3,q6,q4]
         ·rcases step53 k (69) with q3|q3
          ·linarith only[t9,w0,w6,w9,ut,high.eq,q7,wax0,wax1,q0,j7,q6,q8,q5,q4,q3]
          ·linarith only[t9,w0,w6,w1,w4,w9,ut,q7,wax1,eq7,q0,j3,q6,q8,q5,q3]
        ·exfalso;linarith only[t6,t8,hg,high.eq,high.w2,q6,q5,f8]
      ·rcases h.vCases with q8|⟨q8,j4,f4,j2,y1,y6⟩
       ·linarith only[t9,w0,w6,t5,w1,w9,ut,high.eq,q7,wax0,wax1,q0,j1,j3,q6,q8]
       ·linarith only[t9,w0,w6,w1,w9,t1,ie,high.eq,q7,wax0,wax1,j3,q6,q8,j4,y6]
     ·rcases h.vCases with q6|⟨q6,j0,f1,j8,g5,o1⟩
      ·rcases step53 k (69) with q8|q8
       ·exfalso;linarith only[t6,lm,high.eq,q7,wax0,j1,q6,q8]
       ·linarith only[t9,w0,w6,t6,w1,w4,w9,ut,high.eq,q7,wax1,eq7,q0,j3,q6,q8]
      ·exfalso;linarith only[t6,w1,high.w2,j7,q6,j0]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j1,j3]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j1,j3]
    ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3,f9⟩|⟨q0,j1,j7,j3,f9⟩
     ·linarith only[t9,w0,w6,w1,w9,t3,uv,av,ie,lm,high.eq,high.w2,q7,wax1,ge8,j1]
     ·linarith only[t9,w0,w6,t5,w1,t7,w9,ut,high.eq,high.w2,q7,wax1,ge8,q0,j1,j3]
     ·linarith only[t9,w0,w6,w1,w9,t1,un,uv,ie,high.eq,high.w2,high.w5,q7,wax1,ge8,j3]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax1,ge8,q0,j1,j3]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax1,ge8,q0,j1,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,j1⟩|q0
   ·linarith only[w0,w6,t5,w1,t7,m1,m2,w9,t4,t1,av,la,high.eq,q7,f5,y,q0]
   ·linarith only[w6,t5,w1,t7,m1,m2,w9,t4,t1,av,la,high.eq,q7,f5,y,q0,j1]
   ·linarith only[w0,w6,w1,w9,t3,ut,uv,av,ie,lm,high.eq,high.w2,q7,f5,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,j1,j7⟩|q0
   ·linarith only[w0,w6,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,high.eq,q7,f5,y,q0]
   ·linarith only[t5,w1,m1,m2,w9,t4,t1,un,av,lm,high.w2,q7,f5,y,q0,j1,j7]
   ·linarith only[w0,w6,w1,w9,t3,ut,uv,av,ie,lm,high.eq,high.w2,q7,f5,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,t7,m1,m2,w9,t4,t1,av,cm,lm,high.eq,high.w2,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofP6463x154tr1
section ProofsLocalPay72PriceProofP6463x134tr11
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
theorem pay72PriceProofP6463x134tr11:Rules53 .p 64 ⟨40000003000,40000003000,-39999997000,10394186686,40000000200,-11208968538,-11208968538,0,3618583212,40000000120,1439551578,2072458068,-19500474832,10,1358938645,55949625,2316145263⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j6,f6⟩|⟨q2,q1,j6,f6,g7⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·linarith only[t9,w1,w3,h.b0,h.so,w9,t4,t1,re,ur,ezr,q2,q1,j6,f6]
  ·linarith only[t9,w1,w3,h.b0,h.so,t4,t1,re,ur,ezr,q2,q1,j6,f6,g7]
  ·rcases h.fix with q0|⟨q0,j1,j7⟩
   ·rcases h.noGPay with q6|⟨q6,j0⟩|q6
    ·linarith only[t9,w0,w6,t5,t7,t8,w9,t4,ut,az,hz.hw,q2,q1,q0,q6]
    ·exfalso;linarith only[q0,q6]
    ·rcases h.zeros60 with ⟨q8,j4⟩|⟨q8,j4⟩|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩|⟨q8,j4,f4,j2⟩
     ·exfalso;linarith only[q0,q8]
     ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,q2,q1,q0,q6,j4]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f8⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[j4,q5]
      ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,f4,j2,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5]
      ·linarith only[t9,w0,w6,t5,t8,w3,w9,w8,ut,ezr,erz,q2,q1,q0,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,f4,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f8⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[j4,q5]
      ·linarith only[t9,w0,w6,t5,w1,w3,w9,t1,ut,ezr,erz,q2,q1,j2,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5]
      ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,f8]
      ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,ez,erz,q2,q1,q0,j2,q5]
      ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q5]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q5]
     ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,ez,erz,q2,q1,q0,f4,j2]
     ·rcases h.neg hz with q5|⟨q5,f8⟩
      ·rcases h.zero67 with q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,erz,q2,q1,q0,j2,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,f3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,ut,ez,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q3]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,w3,w9,ut,ezr,erz,q2,q1,q0,j2,f7,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t8,w3,w9,w8,ut,ezr,hz.hw,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q4]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,w3,w9,ut,ezr,erz,q2,q1,q0,j2,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t8,w3,w9,w8,ut,ezr,hz.hw,q2,q1,q0,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
       ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
        ·exfalso;linarith only[q0,q3]
        ·exfalso;linarith only[j4,q3]
        ·linarith only[t9,w0,w6,t5,w3,w9,ut,ezr,erz,q2,q1,q0,j2,q4,q3]
        ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3,f3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
        ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q3]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·linarith only[t9,w0,w6,t5,w1,w3,w9,w8,t1,un,ezr,q2,q1,q5,q4]
       ·linarith only[t9,w0,w6,t5,w1,w3,w9,w8,t1,un,ezr,q2,q1,q5,f7]
       ·linarith only[t9,w0,w6,t5,w1,w3,h.q.ha,w9,t1,un,ezr,q2,q1,q5,q4]
       ·linarith only[t9,w0,w6,t5,w1,w3,w9,w8,t1,un,ezr,q2,q1,q5,q4]
       ·linarith only[t9,w0,w6,t5,w1,w3,w9,w8,t1,un,ezr,q2,q1,q5,q4]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,f8⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[j4,q5]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·linarith only[t9,w0,w6,t5,w3,w9,ut,ezr,erz,q2,q1,q0,j2,q5,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,w3,w9,w8,ut,ez,ezr,hz.hw,q2,q1,q0,f7]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q4]
       ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·linarith only[t9,w0,w6,t5,w3,w9,t1,un,ezr,hz.hw,q2,q1,j2,f8,q4]
       ·linarith only[t9,w0,w6,t5,w9,w8,ut,ez,ezr,erz,hz.hw,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,t8,w3,w9,w8,ut,ezr,hz.hw,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q4]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q5]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·linarith only[t9,w0,w6,t5,w3,w9,ut,ezr,erz,q2,q1,q0,j2,q5,q4]
       ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,f7]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f7⟩|q4|q4|q4
       ·exfalso;linarith only[q0,q4]
       ·exfalso;linarith only[j4,q4]
       ·linarith only[t9,w0,w6,t5,w3,w9,ut,ezr,erz,q2,q1,q0,j2,q5,q4]
       ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,ez,erz,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,f7]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,j2,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,q4]
   ·rcases h.cash67 with q6|⟨q6,j0⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,t3,ezr,az,hz.hw,q2,q1,j0]
  ·linarith only[t9,w0,w6,t5,t7,t8,w3,t3,rb,ezr,az,hz.hw,q2,q1,j6]
  ·rcases h.fix with q0|⟨q0,j1,j7⟩
   ·rcases h.zeros60 with ⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t9,w0,w6,t5,t7,w3,w9,w8,ut,rb,ez,q2,q1,q0,j0]
    ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,w8,ut,erz,q2,q1,q0,j8]
    ·linarith only[t9,w0,w6,t5,w3,w9,w8,ut,ez,ezr,erz,q2,q1,q0,j8]
    ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,ut,erz,q2,q1,q0,f1,j8]
    ·linarith only[t9,w0,w6,t7,t8,w3,w9,w8,re,ut,rb,q2,q1,q0,j8]
    ·linarith only[t9,w0,w6,t7,t8,w3,w9,w8,ut,rb,ezr,q2,q1,q0,j8]
   ·rcases h.cash67 with q6|⟨q6,j0⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t9,w0,w6,t5,t7,t8,w3,w9,t3,ezr,az,hz.hw,q2,q1,j0]
  ·linarith only[t9,w0,w1,w9,t4,ut,uv,uk,ez,kz,kwz,q2,q1,j6]
  ·linarith only[t9,w0,w6,w1,t4,ut,uv,uk,ez,kz,kwz,q2,q1,j6]
  ·rcases h.vCases with q0|⟨q0,j1,j7,j3,f9,y4⟩
   ·rcases h.fix with q6|⟨q6,j0,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
     ·exfalso;linarith only[t7,ez,kwz,q2,q8]
     ·linarith only[t9,w0,w6,t5,w1,h.b0,h.so,w9,t4,ut,kwz,q1,q0,q6,q8]
    ·rcases h.uCases with q8|⟨q8,j4,f4,j2,y1⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
      ·exfalso;linarith only[t7,ez,kwz,q2,q5]
      ·linarith only[t9,w0,w6,t5,w1,h.b0,h.so,w9,t4,kwz,q1,q0,q6,q8,q5]
     ·rcases h.cash67 with q5|⟨q5,f8⟩
      ·exfalso;linarith only[q6,q5]
      ·linarith only[t9,w0,w6,h.q.he.2,w9,t4,uk,ez,kwz,q2,q1,q0,q8,f4,f8]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith only[t9,w0,w6,t8,w9,t4,t1,kz,kwz,q2,q1,q0,y4,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pos;have t5:=h.q.he.1;have w0:=h.q.hL;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,t5,h.q.hi,h.b0,h.so,h.cz,t4,ut,uv,uk,cm,hg,ie,q1,q0]
   ·linarith only[w0,w6,t5,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,h.pay.pole.1,av,cm,hg,ie,q2,q1,q0]
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,t5,h.q.hv.1,h.b0,h.so,h.cz,t4,um,ut,cm,hg,ie,q1,j6,q0]
   ·linarith only[w0,w6,t5,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,h.pay.pole.1,av,cm,hg,ie,q1,j6,q0]
  ·linarith only[w6,t5,h.q.hi,h.b0,h.so,h.cz,t4,um,ut,cm,hg,ie,gr,q2,q1,j6]
  ·linarith only[w0,w6,h.q.hi,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t9:=h.q.hc;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t9,t5,t7,m1,m2,w9,t4,um,ut,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,t5,t7,m1,m2,w9,t4,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,t5,t7,m1,m2,w9,t4,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t9,t5,h.q.hi,h.q.hr,m1,m2,w9,t4,t1,ur,ie,hs,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t5,t7,h.q.ha,m1,m2,w9,t4,t1,av,cm,ie,hs,hL,hX,lmu,q7,y,q0]
   ·linarith only[t5,h.q.hs,m1,m2,w9,t4,t1,ur,cm,ie,hs,rv,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f5⟩|⟨q7,f5⟩|⟨q7,f5⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t5,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[t9,t5,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q6|q6
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q6]
     ·rcases h.uCases with q8|⟨q8,j4,f4,j2,y1⟩
      ·rcases step53 w (83) with q5|q5
       ·linarith only[t9,w0,w1,w9,t4,t1,un,av,hg,high.eq,wax0,wax1,wax2,q0,q6,q5]
       ·linarith only[t9,w0,t7,m1,m2,w9,t4,t1,q7,wax0,wax1,wax2,q0,q6,q8,q5]
      ·exfalso;linarith only[t6,t7,t8,m1,m2,hg,high.eq,wax0,q0,f4]
    ·rcases h.uCases with q6|⟨q6,j0,f1,j8,g5⟩
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,t1,ie,q7,wax0,wax1,wax2,q0,q6]
     ·rcases step53 r (46) with q8|q8
      ·exfalso;linarith only[t7,m1,m2,hg,ie,high.eq,wax0,q0,f1,q8]
      ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,um,uv,q7,wax0,wax1,wax2,j0,q8]
   ·linarith only[t9,w6,t6,t7,w9,t1,t3,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3,f9⟩|⟨q0,j1,j7,j3,f9⟩
     ·rcases h.cash67 with q6|⟨q6,j0⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
       ·rcases splitGap53 h.modT (by decide) (55) with q5|q5
        ·rcases step53 r (42) with q4|q4
         ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q4]
         ·rcases h.vCases with q3|⟨q3,f3,o7,o8,o2,o9⟩
          ·rcases h.uCases with q9|⟨q9,g0,g2,y3,g6⟩
           ·rcases step53 k (69) with j5|j5
            ·linarith only[t9,w0,w6,w9,lm,high.eq,q7,wax0,wax1,j0,q8,q5,q4,q3,q9,j5]
            ·linarith only[t9,w0,w6,w1,w4,w9,q7,wax1,eq7,j0,q8,q5,q4,q3,q9,j5]
           ·exfalso;linarith only[t6,t7,t8,hg,lm,q8,g2]
          ·exfalso;linarith only[q0,o2]
        ·rcases step53 p (155) with q4|q4
         ·rcases step53 r (42) with q3|q3
          ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q3]
          ·rcases h.vCases with q9|⟨q9,g0,g2,y3,g6,o3⟩
           ·rcases h.uCases with j5|⟨j5,o4,y5,o5,o6⟩
            ·rcases step53 T (227) with j9|j9
             ·rcases splitGap53 h.modT (by decide) (56) with f0|f0
              ·exfalso;linarith only[t7,un,ie,lm,high.eq,q7,wax0,j0,q8,q4,q3,f0]
              ·exfalso;linarith only[un,j9,f0]
             ·rcases step53 k (68) with f0|f0
              ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q7,wax0,f0]
              ·rcases step53 i (0) with f2|f2
               ·exfalso;linarith only[t3,high.eq,high.w5,q7,eq7,q8,q4,f0,f2]
               ·rcases step53 T (231) with g1|g1
                ·rcases splitGap53 h.modT (by decide) (57) with g3|g3
                 ·exfalso;linarith only[t6,un,high.eq,q7,eq7,j0,q8,q4,f0,f2,g3]
                 ·exfalso;linarith only[un,g1,g3]
                ·linarith only[t9,w0,w6,w9,t3,ie,high.eq,q7,wax1,eq7,q3,q9,j5,f0,f2,g1]
            ·exfalso;linarith only[t6,t7,t8,hg,lm,q8,y5]
           ·exfalso;linarith only[un,q5,g6]
         ·rcases step53 w (85) with q3|q3
          ·linarith only[t9,w0,w6,t7,w9,t3,un,av,hg,high.eq,wax0,wax1,j0,q8,q5,q3]
          ·rcases h.vCases with q9|⟨q9,g0,g2,y3,g6,o3⟩
           ·rcases h.uCases with j5|⟨j5,o4,y5,o5,o6⟩
            ·rcases step53 k (68) with j9|j9
             ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q7,wax0,j9]
             ·rcases step53 T (224) with f0|f0
              ·rcases step53 i (0) with f2|f2
               ·exfalso;linarith only[t6,lm,high.eq,q7,q8,q3,f2]
               ·linarith only[t9,w0,w6,w9,ie,high.eq,q7,wax1,eq7,j0,q3,q9,j5,j9,f0,f2]
              ·rcases step53 i (0) with f2|f2
               ·exfalso;linarith only[t6,lm,high.eq,q7,q8,q3,f2]
               ·linarith only[t9,w0,w6,w9,ie,high.eq,q7,wax1,eq7,j0,q4,q3,q9,j5,j9,f2]
            ·exfalso;linarith only[t6,t7,t8,hg,lm,q8,y5]
           ·exfalso;linarith only[un,q5,g6]
       ·rcases h.uCases with q5|⟨q5,f8,g8,g9,y2⟩
        ·rcases step53 p (176) with q4|q4
         ·rcases step53 T (212) with q3|q3
          ·rcases step53 k (69) with q9|q9
           ·exfalso;linarith only[t7,un,ie,lm,high.eq,high.w5,q7,wax0,j0,q4,q3,q9]
           ·linarith only[t9,w0,w6,t7,w9,t3,ie,high.eq,q7,wax1,eq7,j0,q5,q4,q3,q9]
          ·rcases step53 k (69) with q9|q9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j5|j5
            ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q7,wax0,q8,q9,j5]
            ·rcases splitGap53 h.modT (by decide) (54) with j9|j9
             ·linarith only[t9,w0,w6,t7,w9,ya,ie,high.eq,high.w5,q7,wax0,wax1,j0,q5,q9,j5,j9]
             ·linarith only[t9,w0,w6,t7,w9,t3,ya,ie,high.eq,high.w5,q7,wax0,wax1,q8,q5,j5,j9]
           ·linarith only[t9,w0,w6,t7,w9,t3,ie,high.eq,q7,wax1,eq7,j0,q8,q5,q4,q9]
         ·rcases step53 k (69) with q3|q3
          ·linarith only[t9,w0,w6,t7,w9,ie,high.eq,high.w5,q7,wax0,wax1,j0,q8,q5,q4,q3]
          ·linarith only[t9,w0,w6,t5,w1,w9,t3,ie,high.eq,q7,wax1,eq7,j0,q8,q5,q3]
        ·rcases step53 k (69) with q4|q4
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
          ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q7,wax0,q8,q4,q3]
          ·rcases step53 r (44) with q9|q9
           ·exfalso;linarith only[t7,ya,hg,ie,lm,q8,q3,q9]
           ·rcases step53 e (0) with j5|j5
            ·exfalso;linarith only[t7,ie,high.w5,q7,wax0,q4,q9,j5]
            ·linarith only[t9,w0,w6,w9,t3,um,uv,ie,high.eq,high.w5,q7,wax0,wax1,j0,q9,j5]
         ·rcases step53 r (44) with q3|q3
          ·exfalso;linarith only[hg,high.eq,eq7,g8,q4,q3]
          ·linarith only[t9,w0,w6,t5,w1,w9,t3,uv,high.eq,q7,wax1,eq7,j0,q5,q4,q3]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
      ·rcases step53 r (42) with q8|q8
       ·exfalso;linarith only[t7,t8,w4,hg,lm,high.eq,j1,q8]
       ·rcases step53 p (478) with q5|q5
        ·exfalso;linarith only[t6,t7,t8,high.eq,q7,wax0,j1,j3,q6,q5]
        ·rcases h.vCases with q4|⟨q4,f7,y8,y9,o0,t0⟩
         ·rcases step53 k (69) with q3|q3
          ·linarith only[t9,w0,w6,w9,ut,high.eq,q7,wax0,wax1,q0,j7,q6,q8,q5,q4,q3]
          ·linarith only[t9,w0,w6,w1,w4,w9,ut,q7,wax1,eq7,q0,j3,q6,q8,q4,q3]
         ·exfalso;linarith only[t6,t8,hg,high.eq,high.w2,q6,q4,f7]
      ·linarith only[t9,w0,w6,t5,w1,w9,ut,ie,high.eq,q7,wax0,wax1,q0,j1,j3,q6]
     ·rcases h.vCases with q6|⟨q6,j0,f1,j8,g5,o1⟩
      ·rcases step53 i (0) with q8|q8
       ·linarith only[t9,w0,w6,w4,w9,ut,lm,high.eq,q7,wax0,wax1,q0,j1,j3,q6,q8]
       ·exfalso;linarith only[t6,j1,q6,q8]
      ·exfalso;linarith only[t6,w1,high.w2,j7,q6,j0]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j1,j3]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j1,j3]
    ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3,f9⟩|⟨q0,j1,j7,j3,f9⟩
     ·linarith only[t9,w0,w6,t7,t8,w9,t3,av,ie,lm,high.eq,high.w2,q7,wax1,ge8,j1]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,high.eq,high.w2,q7,wax1,ge8,q0,j1,j3]
     ·linarith only[t9,w0,w6,t6,w9,ut,ie,lm,high.eq,high.w2,high.w5,q7,wax1,ge8,q0,j3]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax1,ge8,q0,j1,j3]
     ·linarith only[t9,w0,w6,t5,t7,w9,ut,ie,lm,high.eq,q7,wax1,ge8,q0,j1,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,j1⟩|q0
   ·linarith only[w0,w6,t5,t7,m1,m2,w9,t4,t1,un,av,ie,high.eq,q7,f5,y,q0]
   ·linarith only[w6,t5,t7,w4,m1,m2,w9,t4,t1,av,ie,high.eq,q7,f5,y,q0,j1]
   ·linarith only[w0,w6,t7,w9,t4,t1,t3,av,ie,lm,high.eq,high.w2,q7,f5,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,j1,j7⟩|q0
   ·linarith only[w0,w6,t5,t7,m1,m2,w9,t4,t1,un,av,ie,high.eq,q7,f5,y,q0]
   ·linarith only[t5,w1,t7,m1,m2,w9,t4,t1,av,lm,high.w2,q7,f5,y,q0,j1,j7]
   ·linarith only[w0,w6,t6,t7,w9,t1,t3,av,ie,lm,high.eq,high.w2,q7,f5,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,lm,high.w2,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofP6463x134tr11
section ProofsLocalPay72PriceProofP6463x236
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
theorem pay72PriceProofP6463x236 {P:ℤ} (hp0:2048≤P):Rules53 .p P ⟨30000003000,3000,-29547674549,1745606342,30000008000,-30000000000,-6229440588,0,3097632815,30000005000,1467349263,1994124966,-13601422574,30000000100,431147447,835403219,1561771521⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w3:=h.q.hr;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j6,f6⟩|⟨q2,q1,j6,f6,g7⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
    ·linarith only[t9,t7,t8,m0,h.so,w9,t4,ez,ezr,q2,q1,j6,f6,q0,q6]
    ·linarith only[t9,t7,w3,m0,h.so,w9,t4,re,ez,ezr,q2,q1,j6,f6,q6]
   ·rcases step53 k (-1) with q6|q6
    ·linarith only[t9,t5,t7,w3,h.so,w9,t4,ut,ez,q2,q1,j6,f6,q0,q6]
    ·rcases step53 e (0) with q8|q8
     ·linarith only[t9,w3,m0,w9,t4,t1,un,ezr,erz,q2,q1,j6,f6,q6,q8]
     ·linarith only[t9,h.q.hi,m0,w9,t4,re,ut,ez,erz,q2,q1,j6,f6,q0,q8]
   ·linarith only[t9,h.q.he.2,h.q.hi,m0,w9,t4,ut,ez,erz,q2,q1,j6,f6,q0,j1,j7]
   ·linarith only[t9,h.q.he.2,h.q.hi,m0,w9,t4,ut,ez,erz,q2,q1,j6,f6,q0,j1,j7]
   ·linarith only[t9,h.q.hi,t7,m0,w9,t4,ut,ez,erz,q2,q1,j6,f6,q0,j1,j7]
   ·linarith only[t9,t7,m0,w9,t4,ut,ez,erz,q2,q1,j6,f6,q0,j1,j7,j3]
   ·linarith only[t9,t7,m0,h.so,w9,t4,ut,ez,q2,q1,j6,f6,q0,j1,j7,j3]
  ·linarith only[t9,t7,t8,m0,h.so,t4,t1,un,hmin,ez,ezr,q2,q1,j6,f6,g7]
  ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
   ·exfalso;linarith only[t5,t7,t8,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q6|⟨q6,j0⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,t3,un,av,hmin,ez,ezr,hz.hw,q2,q1,j0]
   ·rcases h.zeros60 with ⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩
    ·rcases h.cash67 with q8|⟨q8,j4⟩
     ·exfalso;linarith only[q6,q8]
     ·linarith only[t9,w0,w6,t7,t8,m0,w9,um,hmin,ezr,erz,az,hz.hw,q2,q1,q0,j4]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,w8,re,ut,hmin,ez,q2,q1,q0,q6,j0]
    ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,j4⟩|q8|q8|q8
     ·exfalso;linarith only[q6,q8]
     ·exfalso;linarith only[j0,q8]
     ·linarith only[t9,w0,w6,t5,t8,m0,w9,t1,re,un,hmin,ezr,q2,q1,f1,j8,q8]
     ·rcases splitMultiple53 hwke (by decide) (426) with q5|q5
      ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,ut,hmin,ez,erz,q2,q1,q6,q8,q5]
      ·rcases splitMultiple53 h.hd (by decide) (128) with q4|q4
       ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,t3,ut,erz,q2,q1,q6,q8,q5,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with q3|q3
        ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,ut,ay,ez,erz,q2,q1,q6,q8,q4,q3]
        ·rcases step53 a (690) with q9|q9
         ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,ut,ez,hz.hw,q2,q1,q6,q8,q4,q9]
         ·rcases splitMultiple53 hwke (by decide) (430) with j5|j5
          ·linarith only[t9,w0,w6,t7,m0,w9,w8,ut,ez,erz,q2,q1,q6,q8,q4,q9,j5]
          ·rcases splitGap53 h.q.hp (by decide) (172) with j9|j9
           ·linarith only[t9,w0,w6,t7,m0,w9,w8,ut,ez,erz,q2,q1,q6,q8,q9,j5,j9]
           ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,t3,ut,ez,erz,q2,q1,q6,q8,j9]
     ·linarith only[t9,w0,w6,t7,t8,w3,m0,w9,w8,re,ut,hmin,q2,q1,q6,q8,j4]
     ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,ut,hmin,erz,az,q2,q1,q6,f1,q8]
     ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,hmin,erz,q2,q1,q6,q8]
     ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,hmin,erz,q2,q1,q6,q8]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,w8,re,ut,hmin,ez,q2,q1,q0,q6,j8]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,ut,hmin,ez,az,hz.hw,q2,q1,q6,f1,j8]
    ·rcases h.zero67 with q8|q8|q8|⟨q8,j4⟩|q8|q8|q8
     ·exfalso;linarith only[q6,q8]
     ·exfalso;linarith only[j0,q8]
     ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,ut,hmin,ez,hz.hw,q2,q1,q6,j8,q8]
     ·linarith only[t9,w0,w6,t7,t8,w3,m0,w9,w8,ut,hmin,ezr,hz.hw,q2,q1,q6,j4]
     ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,re,ut,hmin,hz.hw,q2,q1,q6,j8,q8]
     ·linarith only[t9,w0,w6,t7,t8,w3,m0,w9,w8,re,ut,hmin,hz.hw,q2,q1,q6,q8]
     ·linarith only[t9,w0,w6,t7,t8,w3,m0,w9,w8,re,ut,hmin,hz.hw,q2,q1,q6,q8]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,w8,re,ut,hmin,ez,q2,q1,q0,q6,j8]
  ·linarith only[t9,w0,w6,t5,t7,t8,w3,h.q.ha,m0,t3,rb,hmin,ezr,erz,q2,q1,j6]
  ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
   ·exfalso;linarith only[t5,t7,t8,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q6|⟨q6,j0⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,t3,un,av,hmin,ez,ezr,hz.hw,q2,q1,j0]
   ·rcases h.zeros60 with ⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩|⟨q6,j0,f1,j8⟩
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,um,hmin,ez,ezr,az,hz.hw,q2,q1,q0,j0]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,w8,re,ut,hmin,ez,q2,q1,q0,q6,j0]
    ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,w8,ut,hmin,erz,q2,q1,q0,q6,j8]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,w8,re,ut,hmin,ez,q2,q1,q0,q6,j8]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,ut,hmin,ez,az,hz.hw,q2,q1,q6,f1,j8]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,w8,re,ut,hmin,ez,q2,q1,q0,q6,j8]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,w8,re,ut,hmin,ez,q2,q1,q0,q6,j8]
  ·linarith only[t9,w0,t7,t8,m0,w9,t4,um,ut,uk,hmin,ez,kwz,q2,q1,j6]
  ·linarith only[t9,w0,w6,t7,t8,m0,t4,um,ut,uk,hmin,ez,kwz,q2,q1,j6]
  ·linarith only[t9,w0,w6,t7,t8,m0,w9,t4,um,ut,uk,hmin,ez,kwz,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pos;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[t9,h.q.hL,w6,t7,t8,h.bi,h.cz,t4,h.pay.floor,um,ut,av,uk,hmin,hg,ie,q1,q0]
   ·linarith only[t9,h.q.hL,w6,t7,t8,h.q.ha,h.bi,h.so,h.cz,t4,ut,av,hmin,hg,ie,q2,q1,q0]
  ·linarith only[t9,h.q.hL,w6,h.bi,h.so,h.cz,t4,um,ut,uv,hmin,hg,ie,gr,her,q1,j6]
  ·rcases hf with q0|q0
   ·linarith only[t9,w6,t7,t8,h.bi,h.so,h.cz,t4,um,ut,hmin,hg,ie,q2,q1,j6,q0]
   ·linarith only[t9,w6,h.bi,h.so,h.cz,t4,un,ut,av,hmin,hg,ie,her,hw,q2,q1,j6,q0]
  ·linarith only[h.q.hL,w6,t7,t8,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pos;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w9:=h.cz;have m0:=h.bi;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t7,t8,h.q.ha,m0,m2,w9,t4,ut,av,hmin,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t9,t7,t8,m0,m2,w9,t4,um,ut,hmin,hg,ie,hk,hX,lmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t7,t8,h.q.ha,m0,m2,w9,t4,ut,av,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,q0]
    ·linarith only[t9,t7,t8,m0,m2,w9,t4,um,ut,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t7,t8,h.q.ha,m0,m2,w9,t4,ut,av,hmin,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,t7,t8,m0,m2,w9,t4,um,ut,hmin,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t9,m0,m2,w9,t4,re,ut,ur,ue,hmin,ie,hk,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t7,t8,h.q.ha,m0,m2,w9,t4,ut,av,cm,hmin,ie,hk,hX,lmu,xmu,q7,y,q0]
   ·linarith only[t8,m0,m2,w9,t4,re,ut,uv,uk,cm,hmin,ie,hk,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.floor;have t4:=h.pay.pos;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m0:=h.bi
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
  rcases h.bucket hg with q7|⟨q7,f5⟩|⟨q7,f5⟩|⟨q7,f5⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t7,t8,h.so,w9,t4,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t7,t8,w4,m0,w9,t4,ut,av,hmin,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[t9,t7,t8,w4,m0,w9,t4,ut,av,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hgre (by decide) (-101) with q0|q0
    ·rcases splitMultiple53 hkpe (by decide) (334) with q6|q6
     ·linarith only[t9,w0,t7,t8,m0,w9,t4,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,q0,q6]
     ·rcases splitMultiple53 hgap (by decide) (309) with q8|q8
      ·linarith only[t9,w0,t7,t8,m0,h.so,w9,t4,ut,av,hg,ie,high.eq,wax0,wax1,wax2,q6,q8]
      ·rcases splitMultiple53 hkpe (by decide) (335) with q5|q5
       ·exfalso;linarith only[t7,w4,h.b0,h.so,ie,q0,q8,q5]
       ·rcases splitMultiple53 hgre (by decide) (-102) with q4|q4
        ·rcases splitMultiple53 hwke (by decide) (2023) with q3|q3
         ·linarith only[t9,w0,t7,t8,m0,w9,t4,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,q4,q3]
         ·rcases step53 G (2076) with q9|q9
          ·linarith only[t9,w0,t7,m0,h.so,w9,t4,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,q3,q9]
          ·rcases splitMultiple53 hwke (by decide) (2024) with j5|j5
           ·exfalso;linarith only[high.eq,q7,wax0,q4,q9,j5]
           ·rcases splitGap53 h.q.hp (by decide) (726) with j9|j9
            ·exfalso;linarith only[hg,high.eq,wax0,q4,j5,j9]
            ·rcases splitMultiple53 hgap (by decide) (312) with f0|f0
             ·linarith only[t9,w0,t7,m0,h.so,w9,t4,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,j9,f0]
             ·rcases splitMultiple53 htri (by decide) (103) with f2|f2
              ·linarith only[t9,w0,t7,t8,w4,w9,t4,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,f0,f2]
              ·linarith only[t9,w0,t7,t8,w4,m0,w9,t4,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,f2]
        ·linarith only[t9,w0,t6,t7,t8,w4,w9,t4,ut,av,hg,la,high.eq,wax0,wax1,wax2,q5,q4]
    ·linarith only[t9,w0,t6,t7,t8,w4,w9,t4,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3,f9⟩|⟨q0,j1,j7,j3,f9⟩
    ·linarith only[t9,w6,t7,t8,m0,w9,t3,av,hmin,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,j1]
    ·linarith only[t9,w6,t6,t7,t8,m0,w9,ut,hmin,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j1,j3]
    ·linarith only[t9,w6,t6,t8,m0,w9,ut,hmin,lm,high.eq,high.w5,q7,wax0,wax1,wax2,q0,j1,j3]
    ·linarith only[t9,w6,t7,t8,m0,w9,ut,hmin,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j1,j3]
    ·linarith only[t9,w6,t7,t8,m0,w9,ut,hmin,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j1,j3]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3,f9⟩|⟨q0,j1,j7,j3,f9⟩
     ·rcases h.cash67 with q6|⟨q6,j0⟩
      ·exfalso;linarith only[q0,q6]
      ·linarith only[t9,w0,w6,t7,t8,m0,w9,t3,av,hmin,ie,lm,high.eq,high.w2,q7,wax0,wax1,j0]
     ·linarith only[t9,w0,w6,t6,t7,t8,m0,w9,ut,hmin,high.eq,high.w2,q7,wax0,wax1,q0,j1,j3]
     ·linarith only[t9,w0,w6,t6,t8,m0,w9,ut,hmin,lm,high.eq,high.w5,q7,wax0,wax1,q0,j1,j3]
     ·linarith only[t9,w0,w6,t7,t8,m0,w9,ut,hmin,ie,lm,high.eq,q7,wax0,wax1,q0,j1,j3]
     ·linarith only[t9,w0,w6,t7,t8,m0,w9,ut,hmin,ie,lm,high.eq,q7,wax0,wax1,q0,j1,j3]
    ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3⟩|⟨q0,j1,j7,j3,f9⟩|⟨q0,j1,j7,j3,f9⟩
     ·rcases h.cash67 with q6|⟨q6,j0⟩
      ·exfalso;linarith only[q0,q6]
      ·linarith only[t9,w0,w6,t7,t8,m0,w9,t3,av,hmin,ie,lm,high.eq,high.w2,q7,wax1,ge8,j0]
     ·linarith only[t9,w0,w6,t6,t7,t8,m0,w9,ut,hmin,high.eq,high.w2,q7,wax1,ge8,q0,j1,j3]
     ·linarith only[t9,w0,w6,t6,t8,m0,w9,ut,hmin,lm,high.eq,high.w5,q7,wax1,ge8,q0,j1,j3]
     ·linarith only[t9,w0,w6,t7,t8,m0,w9,ut,hmin,ie,lm,high.eq,q7,wax1,ge8,q0,j1,j3]
     ·linarith only[t9,w0,w6,t7,t8,m0,w9,ut,hmin,ie,lm,high.eq,q7,wax1,ge8,q0,j1,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,j1⟩|q0
   ·linarith only[w0,w6,t7,t8,w4,m0,w9,t4,ut,av,hmin,ie,la,high.eq,q7,f5,y,q0]
   ·linarith only[w6,t7,t8,w4,m0,w9,t4,ut,av,hmin,ie,la,high.eq,q7,f5,y,q0,j1]
   ·linarith only[w0,w6,t7,t8,m0,w9,t3,ut,av,hmin,ie,lm,high.eq,high.w2,q7,f5,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,j1,j7⟩|q0
   ·linarith only[w0,w6,t7,t8,w4,m0,w9,t4,ut,av,cm,hmin,ie,la,high.eq,q7,y,q0]
   ·linarith only[t7,t8,w4,m0,w9,t4,ut,av,cm,hmin,ie,la,high.eq,q7,y,q0,j1,j7]
   ·linarith only[w0,w6,t7,t8,m0,w9,t3,ut,av,cm,hmin,ie,lm,high.eq,high.w2,q7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t7,t8,m0,w9,t4,ut,av,cm,hmin,ie,lm,la,high.eq,high.w2,f5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofP6463x236
