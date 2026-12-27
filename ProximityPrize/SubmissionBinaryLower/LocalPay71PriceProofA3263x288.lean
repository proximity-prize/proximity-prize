import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofA3263x288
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
theorem pay71PriceProofA3263x288:Rules53 .a 32 ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g8:=h.q.he.1;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y5:=h.q.hr;have y8:=h.q.hX;have o0:=h.limit;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q4,j0,j9⟩|⟨q3,q4,j0,j9,f6⟩|⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩
  ·linarith only[y2,o2,o1,g7,g4,h.oddLimit,re,un,ue,yn,ezr,erz,q3,q4,j0,j9]
  ·linarith only[y2,o2,g7,g4,h.oddLimit,re,un,ue,yn,ezr,erz,q3,q4,j0,j9,f6]
  ·rcases h.noGPay with q5|⟨q5,j3⟩|q5
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩
    ·rcases h.cash67 with q2|⟨q2,j2⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,h.q.ha,o2,o1,g7,av,ezr,erz,q3,q4,j2]
    ·linarith only[y2,y3,y8,g8,y0,o4,o1,o0,g7,ut,ez,q3,q4,q5,q0,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[y2,y3,y8,y0,y5,o2,o1,g4,un,ezr,hz.hw,q3,q4,j4,q7,q2]
     ·rcases step53 a (10) with q1|q1
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,o2,o1,o0,g7,ut,ez,erz,q3,q4,q0,q2,q1]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,j2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,j4,q2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y0,y5,o2,o1,g4,un,ez,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,o2,o1,o0,ut,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y5,o2,o1,g4,re,un,ez,ezr,q3,q4,q7,j2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y5,o2,o1,g4,re,un,ez,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2]
    ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,j4,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,g4,un,ez,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1,j1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y1,y5,o2,o1,g4,re,un,ezr,q3,q4,q7,j2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y1,y5,o2,o1,g4,re,un,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,g4,un,ez,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1,j1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y1,y5,o2,o1,g4,re,un,ezr,q3,q4,q7,j2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,g4,un,ez,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q5,q0]
    ·linarith only[y2,y3,y8,g8,y0,y1,h.q.ha,o2,o1,g7,av,ezr,erz,q3,q4,q6]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩
    ·rcases h.cash67 with q2|⟨q2,j2⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,h.q.ha,o2,o1,av,erz,az,q3,q4,q5,j2]
    ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,q3,q4,q5,q0,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[y2,y3,y8,y0,y5,o2,o1,g4,un,ezr,hz.hw,q3,q4,j4,q7,q2]
     ·rcases step53 a (10) with q1|q1
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,o2,o1,o0,g7,ut,ez,erz,q3,q4,q0,q2,q1]
     ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,ezr,q3,q4,q0,q2,j2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,j4,q2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2]
    ·rcases h.neg hz with q2|⟨q2,j2⟩
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[q6,q9]
       ·linarith only[y2,y3,y8,y0,y5,o2,o1,g4,un,ez,ezr,q3,q4,q7,q1,q9]
       ·linarith only[y2,y3,y8,g8,o2,o1,o0,ut,ez,erz,hz.hw,q3,q4,q0,q7,q9]
       ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,f7]
       ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q9]
       ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q9]
       ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q9]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[q6,q9]
       ·linarith only[y2,y3,y8,g8,y0,y1,o2,o1,g4,un,ezr,q3,q4,q7,j1,q9]
       ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q7,q9]
       ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,f7]
       ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q9]
       ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q9]
       ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q9]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[q6,q9]
       ·linarith only[y2,y3,y8,y5,o2,o1,g4,re,un,ez,ezr,q3,q4,q7,q1,q9]
       ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q7,q9]
       ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,f7]
       ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q9]
       ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q9]
       ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q9]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,g8,y4,y5,o2,o1,o0,g4,un,ezr,q3,q4,q2,q1]
      ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,o0,g4,un,ezr,q3,q4,q2,j1]
      ·linarith only[y2,y3,y8,g8,y5,h.q.ha,o2,o1,g4,un,ez,ezr,q3,q4,q2,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,g4,un,ez,ezr,q3,q4,q2,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,g4,un,ez,ezr,q3,q4,q2,q1]
    ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,j4,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,g4,un,ez,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y1,y5,o2,o1,g4,re,un,ezr,q3,q4,q7,j2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y1,y5,o2,o1,g4,re,un,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,g4,un,ez,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,y1,y5,o2,o1,g4,re,un,ezr,q3,q4,q7,j2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q2]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q6,q1]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,g4,un,ez,ezr,q3,q4,q7,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,j1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,q7,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q1]
     ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q2]
  ·linarith only[y2,y3,y8,y0,y5,o2,g7,g4,h.pay.floor,re,av,ezr,erz,q3,q4,j0]
  ·linarith only[y2,y3,y8,g8,y0,o2,o1,h.pay.floor,ut,rb,ez,ezr,erz,az,q3,q4]
  ·rcases h.vCases with q5|⟨q5,j3,j6,j5,f0,f3⟩
   ·rcases h.fix with q0|⟨q0,q6,j4⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
     ·exfalso;linarith only[y0,ez,kwz,q3,q2]
     ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j8,f4⟩|⟨q1,j1,j8,f4⟩|⟨q1,j1,j8,f4⟩|⟨q1,j1,j8,f4⟩|⟨q1,j1,j8,f4⟩
      ·exfalso;linarith only[q0,q1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
       ·rcases step53 r (8) with f5|f5
        ·linarith only[y2,y3,y4,o2,o4,o1,g7,ut,q3,q4,j0,q5,q0,q2,f5]
        ·linarith only[y2,y3,g9,y4,o2,o1,g7,ut,ay,q3,q4,j0,q5,q0,j1,q9,f5]
       ·rcases step53 w (0) with f5|f5
        ·linarith only[y2,y3,y4,h.q.hK,o2,o1,g7,ut,q3,q4,j0,q5,q0,q2,f5]
        ·linarith only[y2,y3,g9,y0,o2,o4,o1,g7,ut,ez,q3,q4,j0,q0,f5]
      ·linarith only[y2,y3,g9,y4,o2,o4,o1,g7,ut,q3,q4,j0,q5,q0,j1,j8]
      ·linarith only[y2,y3,g9,y4,o2,o4,o1,g7,ut,q3,q4,j0,q5,q0,j1,j8]
      ·linarith only[y2,y3,g9,y4,o2,o4,o1,g7,ut,q3,q4,j0,q5,q0,j1,j8]
      ·linarith only[y2,y3,g9,y0,o2,o4,o1,ut,ez,q3,q4,j0,q0,j1,j8,f4]
      ·linarith only[y2,y3,g9,y0,o2,o4,o1,ut,ez,q3,q4,j0,q0,j1,j8,f4]
    ·rcases h.uCases with q2|⟨q2,j2,f1,f2,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
      ·exfalso;linarith only[y0,ez,kwz,q3,q1]
      ·linarith only[y2,y3,g9,y4,o2,o4,o1,g7,q3,q4,j0,q5,q0,q2,q1]
     ·rcases h.cash67 with q1|⟨q1,j1⟩
      ·exfalso;linarith only[q0,q1]
      ·linarith only[y2,y3,g9,o2,o1,g7,uk,ez,kwz,q3,q4,j0,q5,q2,f1,j1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q0|⟨q0,q6⟩
    ·linarith only[y2,y3,y4,o2,o1,g7,g4,q3,q4,j0,q5,j5,f3,ve,q0]
    ·linarith only[y2,y3,y4,o2,o1,g7,g4,kz,q3,q4,j0,q5,f3,ve,q6]
  ·linarith only[y2,y3,y8,y4,o2,g7,ut,uv,uk,ez,kz,kwz,q3,q4,j0]
  ·linarith only[y2,y3,y8,y4,o2,o1,g7,ut,uv,uk,ez,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have y3:=h.q.hL;have y8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩
  ·rcases hf with q5|q5
   ·linarith only[y3,y8,h.q.hi,h.q.hv.2,h.bi,h.cz,g7,h.pay.floor,ut,uv,av,uk,cm,hg,ie,q4,q5]
   ·linarith only[y3,y8,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,g7,g4,av,cm,hg,ie,q3,q4,q5]
  ·rcases hf with q5|q5
   ·linarith only[y3,y8,h.q.hv.2,h.bi,h.so,h.cz,g7,um,ut,uv,cm,hg,ie,q3,j0,q5]
   ·linarith only[y3,y8,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,g7,g4,av,cm,hg,ie,q4,j0,q5]
  ·linarith only[y8,h.q.hi,h.bi,h.cz,g7,ut,uv,cm,hg,ie,ef,gr,her,q3,q4,j0]
  ·linarith only[y3,y8,h.q.hv.2,h.bi,h.cz,g4,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g8:=h.q.he.1;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y0,h.q.ha,o2,o4,o1,g7,g4,av,hg,ie,hs,hL,hX,wax0,wax1,q5]
    ·linarith only[y2,y1,o2,o4,o1,g7,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y0,h.q.ha,o2,o4,o1,g7,g4,av,hg,ie,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y1,o2,o4,o1,g7,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y0,h.q.ha,o2,o4,o1,g7,g4,av,hg,ie,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y1,o2,o4,o1,g7,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
   ·linarith only[y2,h.q.hi,o2,o4,o1,g7,g4,uk,ur,ie,hk,rv,q8,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[g8,y0,h.q.hr,h.q.ha,o2,o4,o1,g7,g4,av,cm,ie,hs,lmu,xmu,q8,y,q5]
   ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
    ·exfalso;linarith only[q8,q0]
    ·linarith only[o2,o4,o1,g7,ut,uv,ur,ue,ie,hk,rv,lmu,xmu,q8,y,q5,q6]
    ·rcases nearDiv53 nuq with q2|⟨q2,j2⟩
     ·linarith only[y1,o2,o4,o1,g7,um,ut,uv,ie,hk,lmu,xmu,y,q5,q0,q6,q2]
     ·linarith only[h.q.hi,o2,o4,o1,g7,g4,uk,ur,ie,hk,rv,xmu,y,q0,q6,q2,j2]
    ·linarith only[o2,o4,o1,g7,ut,uv,ur,ue,cm,ie,hk,rv,lmu,xmu,y,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g6:=h.pay.floor;have g7:=h.pay.pos;have g8:=h.q.he.1;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y6:=h.q.ha;have y8:=h.q.hX;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,j7⟩|⟨q8,j7⟩|⟨q8,j7⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y0,y1,y6,h.b0,o4,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y0,y1,y6,h.b0,o4,hg,hw,high.eq,wax0]
   ·linarith only[y2,y8,y0,y6,o4,o1,g7,g4,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y2,y3,y8,g8,y0,y6,o2,o4,o1,g7,g4,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[y2,g8,y0,y6,o2,o4,o1,g7,g4,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exfalso;linarith only[g9,y0,y1,y6,h.b0,o4,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[y0,y6,h.b0,o4,hg,ie,high.eq,wax0,q5,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j4,q7,f8,f9⟩
     ·rcases h.uCases with q2|⟨q2,j2,f1,f2,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
       ·linarith only[y2,y3,y4,o2,o1,g7,g4,la,high.eq,q8,wax0,wax1,wax2,q5,q0,q2,q1]
       ·linarith only[y2,y3,g8,y4,o2,o4,o1,g7,g4,q8,wax0,wax1,wax2,q0,q2,q1]
      ·linarith only[y2,y3,g8,o2,o4,o1,g7,um,hg,ie,high.eq,wax0,wax1,wax2,q0,j2,f1]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
      ·exfalso;linarith only[g9,hg,high.eq,wax0,q6,q7,q2]
      ·linarith only[y2,y3,y4,o2,o1,g4,g6,ie,high.eq,q8,wax0,wax1,wax2,q0,q6,f9,q2]
   ·rcases h.mains60 high with ⟨q5,j3⟩|⟨q5,j3,j6,j5⟩|⟨q5,j3,j6,j5⟩|⟨q5,j3,j6,j5,f0⟩|⟨q5,j3,j6,j5,f0⟩
    ·rcases h.cash67 with q0|⟨q0,q6⟩
     ·exfalso;linarith only[q5,q0]
     ·linarith only[y2,y8,g8,y4,o2,o1,g6,av,ie,lm,high.eq,high.w2,q8,wax0,wax1,wax2,q6]
    ·rcases step53 p (53) with q0|q0
     ·linarith only[y2,y8,y0,y1,o2,o1,ut,high.eq,q8,wax0,wax1,wax2,q5,j3,j6,j5,q0]
     ·rcases step53 e (0) with q2|q2
      ·linarith only[y2,y8,y0,y6,o2,o1,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,j5,q2]
      ·linarith only[y2,y8,y1,y6,o2,o1,ut,lm,high.eq,high.w2,q8,wax0,wax1,wax2,q5,q0,q2]
    ·rcases h.vCases with q0|⟨q0,q6,j4,q7,f8,f9⟩
     ·linarith only[y2,y8,g9,o2,o1,ut,lm,high.eq,high.w5,q8,wax0,wax1,wax2,q5,j3,j5,q0]
     ·exfalso;linarith only[g9,y4,high.w2,j6,q0,q6]
    ·linarith only[y2,y8,g9,y0,o2,o1,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,j5]
    ·linarith only[y2,y8,g9,y0,o2,o1,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,j5]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y2,y3,y8,y0,y1,o2,o1,g6,ut,av,ie,lm,high.eq,high.w2,q8,wax0,wax1]
    ·linarith only[y2,y3,y8,y0,y1,o2,o1,g6,ut,av,ie,lm,high.eq,high.w2,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,o2,o4,o1,g7,g4,un,av,ie,lm,high.eq,high.w2,q8,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,o2,o4,o1,g7,g4,un,av,ie,lm,high.eq,high.w2,q8,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,o2,o4,o1,g7,g4,un,av,ie,lm,high.eq,high.w2,q8,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x288
section ProofsLocalPay71PriceProofA3263x286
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
theorem pay71PriceProofA3263x286:Rules53 .a 32 ⟨30000003000,30000003000,-23778125589,2321661048,14045419691,-16367064739,2321653048,0,7901869893,30000005000,1150220487,6337804554,-13134422033,3857243972,671747329,268109679,642873979⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g6:=h.pay.floor;have g7:=h.pay.pos;have g8:=h.q.he.1;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y5:=h.q.hr;have y8:=h.q.hX;have o0:=h.limit;have o1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q4,j0,j9⟩|⟨q3,q4,j0,j9,f6⟩|⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩
  ·linarith only[y2,y4,o1,g7,g4,un,ue,ezr,kz,kwz,q3,q4,j0,j9]
  ·linarith only[y2,y4,g7,g4,un,ue,ezr,kz,kwz,q3,q4,j0,j9,f6]
  ·rcases h.noGPay with q5|⟨q5,j3⟩|q5
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩
    ·linarith only[y2,y3,y8,g8,y0,y5,o1,g7,av,ezr,erz,q3,q4,q5,q6]
    ·linarith only[y2,y3,y8,g8,y0,o1,o0,g7,ut,ez,q3,q4,q5,q0,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o1,ut,erz,q3,q4,q0,j4,q7,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with q1|q1
      ·rcases step53 r (4) with q9|q9
       ·linarith only[y2,y3,y8,g8,y0,y1,o1,o0,ut,erz,q3,q4,q0,q2,q9]
       ·linarith only[y2,y3,y8,g8,y0,o1,g7,ut,ay,erz,q3,q4,q0,q2,q1,q9]
      ·linarith only[y2,y3,y8,g8,o1,o0,g7,h.oddLimit,ut,erz,q3,q4,q5,q0,q2,q1]
     ·linarith only[y2,y3,y8,g8,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2,j2]
     ·linarith only[y2,y3,y8,g8,y0,y1,o1,ut,erz,az,q3,q4,q0,j4,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
    ·linarith only[y2,y3,y8,g8,y0,y5,o1,o0,ut,ez,q3,q4,q5,q0,q7]
    ·linarith only[y2,y3,y8,g8,y0,o1,ut,ez,erz,az,q3,q4,q0,j4,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[y2,y3,y8,y1,o1,o0,g7,ut,ez,q3,q4,q5,q0,q7,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,j2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,ut,erz,q3,q4,q0,q7,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[y2,y3,y8,g8,o1,o0,ut,ez,erz,q3,q4,q5,q0,q7,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,j2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,ut,erz,q3,q4,q0,q7,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
   ·linarith only[y2,y3,y8,g8,y0,y5,h.q.ha,o1,g7,g6,ezr,erz,q3,q4,j3]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩
    ·linarith only[y2,y3,y8,g8,y0,o1,um,ez,ezr,erz,az,q3,q4,q5,q6]
    ·linarith only[y2,y3,y8,g8,y5,o1,o0,ut,ez,ezr,q3,q4,q5,q0,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o1,ut,erz,q3,q4,q0,j4,q7,q2]
     ·rcases splitGap53 h.q.hp (by decide) (2) with q1|q1
      ·linarith only[y2,y3,y8,g8,y0,y1,o1,o0,ut,erz,q3,q4,q0,q2,q1]
      ·linarith only[y2,y3,y8,g8,o1,g7,g6,ut,ez,erz,q3,q4,q0,q2,q1]
     ·linarith only[y2,y3,y8,g8,y5,o1,o0,ut,ez,erz,q3,q4,q0,q2,j2]
     ·linarith only[y2,y3,y8,g8,y0,y1,o1,ut,erz,az,q3,q4,q0,j4,q2]
     ·linarith only[y2,y3,y8,g8,y0,y5,o1,o0,ut,ez,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
    ·linarith only[y2,y3,y8,g8,y5,o1,o0,g4,ut,ez,ezr,q3,q4,q5,q7]
    ·linarith only[y2,y3,y8,g8,y0,o1,ut,ez,erz,az,q3,q4,q0,j4,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[y2,y3,y8,g8,y1,o1,o0,ut,erz,q3,q4,q5,q0,q7,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,j2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,ut,erz,q3,q4,q0,q7,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[y2,y3,y8,g8,o1,o0,ut,ez,erz,q3,q4,q5,q0,q7,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,j2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,ut,erz,q3,q4,q0,q7,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o1,o0,ut,erz,q3,q4,q0,q2]
  ·linarith only[y2,y3,y8,g8,y0,y5,h.q.ha,g7,g4,g6,ezr,erz,q3,q4,j0]
  ·rcases h.noGPay with q5|⟨q5,j3⟩|q5
   ·linarith only[y2,y3,y8,g8,y0,o1,g7,um,ut,ez,erz,az,q3,q4,q5]
   ·linarith only[y2,y3,y8,g8,y0,h.q.ha,o1,g6,av,ez,ezr,erz,q3,q4,j3]
   ·linarith only[y2,y3,y8,g8,y0,h.q.ha,o1,ut,av,ez,erz,az,q3,q4,q5]
  ·rcases h.neg hz with q5|⟨q5,j3⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
    ·exfalso;linarith only[y0,ez,kwz,q3,q0]
    ·rcases h.vCases with q2|⟨q2,j2,f1,f2,g0,g2⟩
     ·rcases h.fix with q1|⟨q1,j1,j8⟩
      ·linarith only[y2,y3,y4,h.q.hK,o1,g7,ut,q3,q4,j0,q5,q0,q2,q1]
      ·linarith only[y2,y3,h.q.he.2,y4,o1,g7,av,uk,q3,q4,j0,q0,q2,q1,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[y2,y3,y4,o1,g7,g4,q3,q4,j0,q5,q2,f2,g2,ve]
   ·rcases h.fix with q0|⟨q0,q6,j4⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
     ·exfalso;linarith only[h.q.he.2,y0,q3,j3,q2]
     ·rcases h.vCases with q1|⟨q1,j1,j8,f4,g3,g1⟩
      ·linarith only[y2,y3,y4,o1,g7,ut,kwz,q3,q4,j0,q5,q0,q2,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
       rcases splitGap53 h.q.hp (by decide) (4) with q9|q9
       ·exfalso;linarith only[q3,j3,q1,ve,q9]
       ·linarith only[y2,y3,g8,y4,o1,g7,g4,q3,q4,j0,q5,q1,g1,q9]
    ·rcases h.cash67 with q2|⟨q2,j2⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[y2,y3,h.q.he.2,y4,o1,un,av,kwz,q3,q4,j0,q5,q6,j4,j2]
  ·linarith only[y2,y3,y8,g8,y4,g7,ut,uv,ez,kz,kwz,q3,q4,j0]
  ·linarith only[y2,y3,y8,g8,y4,o1,g7,ut,uv,ez,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have y3:=h.q.hL;have y4:=h.q.hi;have y8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩
  ·rcases hf with q5|q5
   ·linarith only[y3,y8,y4,h.q.hv.2,h.cz,g7,g4,h.pay.floor,ut,av,uk,cm,hg,ie,q4,q5]
   ·linarith only[y3,y8,h.q.he.1,y4,h.b0,h.so,h.cz,g7,g4,un,av,cm,hg,ie,q3,q4,q5]
  ·rcases hf with q5|q5
   ·linarith only[y3,y8,y4,h.q.hv.2,h.b0,h.so,h.cz,g7,ut,uv,cm,hg,ie,q3,j0,q5]
   ·linarith only[y3,y8,h.q.he.1,y4,h.b0,h.so,h.cz,g7,g4,un,av,cm,hg,ie,q4,j0,q5]
  ·rcases hf with q5|q5
   ·linarith only[y8,y4,h.q.hv.2,h.b0,h.so,h.cz,g7,ut,uv,cm,hg,ie,q3,q4,j0,q5]
   ·linarith only[y8,h.q.he.1,y4,h.b0,h.cz,g7,g4,un,av,cm,hg,ie,ef,q3,q4,j0,q5]
  ·linarith only[y3,y8,h.q.he.2,y4,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g8:=h.q.he.1;have y2:=h.q.hc;have y4:=h.q.hi;have o1:=h.cz;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,o3,o4,o1,g7,g4,un,av,hg,ie,hk,hL,hX,wax0,wax1,q5]
    ·linarith only[y2,y4,h.q.hv.2,o3,o4,o1,g7,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,o3,o4,o1,g7,g4,un,av,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y4,h.q.hv.2,o3,o4,o1,g7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,o3,o4,o1,g7,g4,un,av,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y4,h.q.hv.2,o3,o4,o1,g7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
   ·linarith only[y2,y4,h.q.hr,h.q.hs,o1,g7,g4,ur,ue,ie,hk,q8,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[g8,y4,h.q.ha,o3,o4,o1,g7,ut,av,ur,cm,ie,hs,lmu,xmu,q8,y,q5]
   ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
    ·exfalso;linarith only[q8,q0]
    ·linarith only[g8,y4,o3,o4,o1,g7,ut,ur,ie,hk,rv,lmu,xmu,q8,y,q5,q6]
    ·rcases nearDiv53 nuq with q2|⟨q2,j2⟩
     ·linarith only[y4,o1,g7,g4,ut,uv,ie,hk,hs,lmu,xmu,y,q5,q0,q6,q2]
     ·linarith only[y4,h.q.hr,h.q.hs,o1,g7,g4,ur,ue,ie,hk,xmu,y,q0,q6,q2,j2]
    ·linarith only[g8,y4,o3,o4,o1,g7,ut,ur,cm,ie,hk,rv,lmu,xmu,y,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g6:=h.pay.floor;have g7:=h.pay.pos;have g8:=h.q.he.1;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y6:=h.q.ha;have y8:=h.q.hX;have o1:=h.cz;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,j7⟩|⟨q8,j7⟩|⟨q8,j7⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y0,y1,y6,o3,o4,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y0,y1,y6,o3,o4,hg,hw,high.eq,wax0]
   ·linarith only[y2,y8,y0,o3,o4,o1,g7,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y2,y3,y8,g8,y4,y6,o3,o1,g7,ut,av,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[y2,g8,y4,y6,o3,o1,g7,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exfalso;linarith only[g9,y0,y1,y6,o3,o4,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[y0,y6,o3,o4,hg,ie,high.eq,wax0,q5,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j4,q7,f8,f9⟩
     ·rcases h.uCases with q2|⟨q2,j2,f1,f2,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
       ·linarith only[y2,y3,y4,o3,o4,o1,g7,g4,q8,wax0,wax1,wax2,q5,q0,q2,q1]
       ·linarith only[y2,y3,g8,y4,o3,o4,o1,g7,g4,q8,wax0,wax1,wax2,q0,q2,q1]
      ·linarith only[y2,y3,g8,y4,o3,o4,o1,g7,um,hg,high.eq,wax0,wax1,wax2,q0,j2,f1]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
      ·exfalso;linarith only[g9,hg,high.eq,wax0,q6,q7,q2]
      ·linarith only[y2,y3,y4,o1,g4,g6,ie,high.eq,q8,wax0,wax1,wax2,q0,q6,f9,q2]
   ·rcases h.mains60 high with ⟨q5,j3⟩|⟨q5,j3,j6,j5⟩|⟨q5,j3,j6,j5⟩|⟨q5,j3,j6,j5,f0⟩|⟨q5,j3,j6,j5,f0⟩
    ·rcases h.cash67 with q0|⟨q0,q6⟩
     ·exfalso;linarith only[q5,q0]
     ·linarith only[y2,y8,g8,y4,o1,av,ie,lm,high.eq,high.w2,q8,wax0,wax1,wax2,j3,q6]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·rcases step53 p (53) with q2|q2
      ·exfalso;linarith only[g9,y0,y1,high.eq,q8,wax0,j3,j5,q0,q2]
      ·linarith only[y2,y8,y0,y6,o1,ut,hg,high.eq,high.w2,wax0,wax1,wax2,q5,j6,q0,q2]
     ·linarith only[y2,y8,y4,o1,ut,ie,high.eq,q8,wax0,wax1,wax2,q5,j3,j6,j5,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j4,q7,f8,f9⟩
     ·rcases h.highCash64 high with ⟨q2,j2⟩|q2|⟨q2,j2,f1,f2⟩|⟨q2,j2,f1,f2⟩
      ·exfalso;linarith only[q5,q2]
      ·linarith only[y2,y8,g9,o1,ut,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,j5,q0,q2]
      ·linarith only[y2,y8,y4,o1,ut,high.eq,q8,wax0,wax1,wax2,q5,j3,q0,j2,f1,f2]
      ·rcases step53 w (44) with q1|q1
       ·linarith only[y2,y8,g9,o1,ut,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,q0,f2,q1]
       ·rcases step53 i (0) with q9|q9
        ·linarith only[y2,y8,o1,ut,high.eq,high.w5,q8,wax0,wax1,wax2,q5,j3,q0,f2,q1,q9]
        ·exfalso;linarith only[g9,j3,q0,q9]
     ·exfalso;linarith only[g9,y4,high.w2,j6,q0,q6]
    ·linarith only[y2,y8,g8,y0,o1,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,j5]
    ·linarith only[y2,y8,g8,y0,o1,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,j5]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j3⟩|⟨q5,j3,j6,j5⟩|⟨q5,j3,j6,j5⟩|⟨q5,j3,j6,j5,f0⟩|⟨q5,j3,j6,j5,f0⟩
     ·linarith only[y2,y3,y8,g9,y0,o1,g6,av,ie,lm,high.eq,high.w2,q8,wax0,wax1,j3]
     ·linarith only[y2,y3,y8,g8,y0,o1,ut,ie,high.eq,high.w2,q8,wax0,wax1,q5,j3,j5]
     ·linarith only[y2,y3,y8,g9,o1,g4,un,uv,ie,high.eq,high.w2,high.w5,q8,wax0,wax1,j5]
     ·linarith only[y2,y3,y8,g8,y0,o1,ut,ie,lm,high.eq,q8,wax0,wax1,q5,j3,j5]
     ·linarith only[y2,y3,y8,g8,y0,o1,ut,ie,lm,high.eq,q8,wax0,wax1,q5,j3,j5]
    ·linarith only[y2,y3,y8,g9,y0,o1,g6,ut,av,ie,lm,high.eq,high.w2,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,y4,y6,o3,o1,g7,ut,av,ie,la,high.eq,high.w2,q8,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,y4,y6,o3,o1,g7,ut,av,ie,la,high.eq,high.w2,q8,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,y4,y6,o3,o4,o1,g7,ut,av,ie,high.eq,high.w2,q8,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x286
section ProofsLocalPay71PriceProofA3263x273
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
theorem pay71PriceProofA3263x273:Rules53 .a 32 ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.q.hv.1;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y5:=h.q.hr;have o2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q4,j0,j9⟩|⟨q3,q4,j0,j9,f6⟩|⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩
  ·linarith only[y2,y4,y5,o2,h.so,h.cz,un,ut,ue,yn,ezr,kwz,q4,j9]
  ·linarith only[y2,y4,y5,o2,h.so,un,ut,ue,yn,ezr,kwz,q4,j9,f6]
  ·linarith only[y2,y3,h.q.he.1,y4,y0,y5,o2,h.cz,ut,yn,ezr,erz,q3,q4]
  ·linarith only[y2,y3,h.q.he.1,y4,y0,y5,o2,ut,yn,ezr,erz,q3,q4,j0]
  ·linarith only[y2,y3,h.q.he.1,y4,y0,y5,o2,h.cz,ut,yn,ezr,erz,q3,q4]
  ·rcases h.vCases with q5|⟨q5,j3,j6,j5,f0,f3⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
    ·exfalso;linarith only[y0,ez,kwz,q3,q0]
    ·linarith only[y2,y3,y4,o2,h.so,h.cz,un,ut,uk,yn,q3,j0,q5,q0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q0|⟨q0,q6⟩
    ·linarith only[y2,y3,y4,o2,h.cz,h.pay.pole.1,yn,q3,j0,q5,j5,f3,ve,q0]
    ·linarith only[y2,y3,y4,o2,h.cz,h.pay.pole.1,yn,kz,q3,j0,q5,f3,ve,q6]
  ·linarith only[y2,y3,y4,o2,ut,av,uk,yn,ay,ez,kz,kwz,q3,q4,j0]
  ·linarith only[y2,y3,y4,o2,h.cz,ut,av,uk,yn,ay,ez,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.q.he.2;have y3:=h.q.hL;have y4:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q4⟩|⟨q3,q4,j0⟩|⟨q3,q4,j0⟩|⟨q3,q4⟩
  ·rcases hf with q5|q5
   ·linarith only[y3,g9,y4,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,uk,yn,cm,hg,q4,q5]
   ·linarith only[y3,g9,y4,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,q3,q4,q5]
  ·rcases hf with q5|q5
   ·linarith only[y3,g9,y4,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,yn,cm,hg,q3,j0,q5]
   ·linarith only[y3,g9,y4,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,q4,j0,q5]
  ·linarith only[y4,h.bi,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,q3,q4,j0]
  ·linarith only[y3,g9,y4,h.bi,h.cz,un,ut,uv,yn,cm,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.q.he.2;have y0:=h.q.hv.1;have y2:=h.q.hc;have y4:=h.q.hi;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[y2,g9,y4,y0,h.q.ha,h.b0,o4,o1,ut,av,yn,hg,hk,hL,wax0,wax1,q5]
    ·linarith only[y2,g9,y4,o2,o4,o1,un,ut,uv,yn,hg,hk,hL,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g9,y4,y0,h.q.ha,h.b0,o4,o1,ut,av,yn,hg,hk,wax0,wax1,wax3,q5]
    ·linarith only[y2,g9,y4,o2,o4,o1,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g9,y4,y0,h.q.ha,h.b0,o4,o1,ut,av,yn,hg,hk,wax0,wax1,wax3,q5]
    ·linarith only[y2,g9,y4,o2,o4,o1,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,q5]
   ·rcases h.vCases with q5|⟨q5,j3,j6,j5,f0,f3⟩
    ·linarith only[y2,y4,h.q.hr,h.q.hs,o2,o1,un,ut,ue,yn,hk,q8,wax0,wax2,q5]
    ·have vr:=hv q5
     linarith only[y2,g9,y4,o2,o4,o1,h.pay.pole.1,yn,hk,q8,wax0,wax2,q5,f3,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[g9,y4,y0,h.q.ha,h.b0,o4,o1,re,ut,av,yn,cm,hk,lmu,q8,y,q5]
   ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
    ·exfalso;linarith only[q8,q0]
    ·linarith only[g9,y4,o2,o4,o1,ut,av,ue,yn,ay,hk,rv,lmu,q8,y,q5,q6]
    ·rcases nearDiv53 nuq with q2|⟨q2,j2⟩
     ·linarith only[g9,y4,h.q.hv.2,o2,o4,o1,ut,uv,yn,hk,lmu,y,q5,q0,q6,q2]
     ·rcases h.vCases with q1|⟨q1,j1,j8,f4,g3,g1⟩
      ·linarith only[y4,h.q.hr,h.q.hs,o2,o1,un,ut,ue,yn,hk,y,q0,q6,q2,j2,q1]
      ·have vr:=hv q1
       linarith only[g9,y4,o2,o4,o1,h.pay.pole.1,yn,hk,y,q0,q6,q2,j2,q1,g1,vr]
    ·linarith only[g9,y4,o2,o4,o1,ut,av,ue,yn,ay,cm,hk,rv,lmu,y,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y6:=h.q.ha;have o1:=h.cz;have o2:=h.bi;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,j7⟩|⟨q8,j7⟩|⟨q8,j7⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y0,h.q.hv.2,y6,o3,o4,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y0,h.q.hv.2,y6,o3,o4,hg,hw,high.eq,wax0]
   ·linarith only[y2,g9,y0,o3,o4,o1,ut,av,yn,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y2,y3,g9,y4,y0,o3,o4,o1,ut,av,ay,hg,la,high.eq,wax0,wax1]
   ·linarith only[y2,g9,y4,y0,o3,o4,o1,ut,av,ay,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q5|⟨q5,j3,j6,j5,f0⟩
    ·rcases step53 r (22) with q0|q0
     ·linarith only[y2,y3,g9,y0,y6,o3,o1,g4,yn,hg,la,high.eq,wax0,wax2,q5,q0]
     ·rcases h.vCases with q2|⟨q2,j2,f1,f2,g0,g2⟩
      ·linarith only[y2,y3,g9,y4,o2,o4,o1,g4,yn,q8,wax0,wax2,q5,q0,q2]
      ·linarith only[y2,y3,g9,y4,o3,o4,o1,g4,yn,hg,high.eq,wax0,wax2,q5,q2,j2]
    ·linarith only[y2,y3,g9,y4,y0,o3,o4,o1,um,ay,hg,high.eq,wax0,wax2,j3,j6]
   ·rcases h.vCases with q5|⟨q5,j3,j6,j5,f0,f3⟩
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7⟩|⟨q0,q6,j4,q7,f8⟩|⟨q0,q6,j4,q7,f8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·linarith only[y2,g9,y4,o2,o1,av,ay,lm,high.w5,q8,wax0,wax1,wax2,q5,q0,q2]
      ·rcases h.cash67 with q1|⟨q1,j1⟩
       ·exfalso;linarith only[q0,q1]
       ·rcases step53 r (21) with q9|q9
        ·linarith only[y2,g9,y0,y6,o2,o1,av,yn,hg,lm,high.w2,wax0,wax1,wax2,q2,q9]
        ·linarith only[y2,g9,y4,o2,o1,av,yn,lm,high.eq,q8,wax0,wax1,wax2,q5,q2,q9]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
      ·linarith only[y2,g9,y6,o2,o1,ut,yn,hg,lm,high.eq,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[y2,y4,o2,o1,ut,yn,ay,high.eq,q8,wax0,wax1,wax2,q5,q0,q6,q2]
     ·rcases step53 r (21) with q2|q2
      ·exfalso;linarith only[g9,y6,hg,lm,q5,q6,q2]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
       ·exfalso;linarith only[g9,q2,q1]
       ·linarith only[y2,y4,o2,o1,ut,ay,lm,high.eq,q8,wax0,wax1,wax2,q5,q0,q6,q1]
     ·linarith only[y2,h.q.he.1,o2,o1,ut,ay,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,q0,q6]
     ·linarith only[y2,h.q.he.1,o2,o1,ut,ay,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,q0,q6]
    ·linarith only[y2,g9,y4,o2,o1,g4,yn,high.eq,high.w2,q8,wax0,wax1,wax2,q5,j3,f3]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y2,y3,g9,y4,o2,o1,ut,uv,av,ay,lm,high.eq,high.w2,q8,wax0,wax1]
    ·linarith only[y2,y3,g9,y4,o2,o1,ut,uv,av,ay,lm,high.eq,high.w2,q8,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,g9,y4,o3,o4,o1,ut,av,yn,lm,la,high.eq,high.w2,q8,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,g9,y4,o3,o4,o1,ut,av,yn,lm,la,high.eq,high.w2,q8,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,g9,y4,o3,o4,o1,ut,av,yn,lm,la,high.eq,high.w2,q8,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x273
