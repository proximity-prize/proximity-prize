import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalF128Save72
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x294tsvr0:Rules53 .f 128 ⟨40000003000,39961953943,-39999997000,7905604306,26821374522,-34726978427,-2640439040,0,5534909292,34610869473,872379563,2243617817,-18139819388,10,1450425309,812157269,330054885⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y2:=h.pay.floor;have y3:=h.pay.pos;have y4:=h.q.he.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o2:=h.q.hr;have o4:=h.q.hX;have o6:=h.limit;have o7:=h.cz;have o8:=h.bi;have o9:=h.b0;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y9,o1,h.q.hs,o8,o7,y3,un,ut,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q3|⟨q3,q7,j5⟩
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩
    ·linarith only[q3,q1]
    ·linarith only[y9,o0,o4,y4,o2,o8,o7,o6,ut,rb,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
     ·linarith only[q3,q4]
     ·linarith only[q5,q4]
     ·linarith only[y9,o0,o4,o1,y6,o8,o7,g9,un,ezr,erz,hz.hw,t0,y0,q8,q4]
     ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,o6,ut,ez,erz,t0,y0,q3,q4]
     ·linarith only[y9,o0,o4,y6,o8,o7,o6,g9,un,ez,ezr,erz,hz.hw,t0,y0,q9]
     ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,ut,ez,erz,t0,y0,q3,j2,q4]
     ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,o6,ut,ez,erz,t0,y0,q3,q4]
     ·linarith only[y9,o0,o4,y4,o8,o7,o6,g9,un,ez,ezr,erz,hz.hw,t0,y0,q4]
    ·rcases h.zero66 with q4|q4|q4|q4
     ·linarith only[q3,q4]
     ·linarith only[q5,q4]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q5,q0]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,y4,o1,y6,o2,o8,o7,ut,erz,t0,y0,q3,q0,q2]
       ·linarith only[y9,o0,o4,y4,y8,o8,o7,o6,ut,ezr,erz,hz.hw,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q4,j6]
       ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,ut,erz,t0,y0,q3,j2,q8,q2]
       ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q4,q2]
       ·linarith only[y9,o0,o4,y8,o8,o7,o6,g9,un,ezr,erz,hz.hw,t0,y0,q4,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,o1,o2,o8,o7,ut,ezr,erz,t0,y0,q3,q4,j1,q2]
       ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,o2,o8,o7,o6,ut,ezr,erz,t0,y0,q3,q4,q2,j6]
       ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,ut,erz,t0,y0,q3,j2,q8,q2]
       ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q4,q2]
       ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q2]
      ·linarith only[y9,o0,o4,o1,o2,o8,o7,ut,ezr,erz,t0,y0,q3,q8,q4,q0]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,o1,o2,o8,o7,ut,ezr,erz,t0,y0,q3,q4,q0,q2]
       ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,o2,o8,o7,o6,ut,ezr,erz,t0,y0,q3,q4,q2,j6]
       ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,ut,erz,t0,y0,q3,j2,q8,q2]
       ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q4,q2]
       ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q2]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y4,o1,y6,o8,o7,ut,ezr,erz,t0,y0,q3,q4,q0]
      ·linarith only[y9,o0,o4,o1,y6,o8,o7,g9,un,ezr,erz,t0,y0,q8,q4,j1]
      ·linarith only[y9,o0,o4,o1,y6,o2,h.q.ha,o8,o7,ut,erz,t0,y0,q3,q8,q0]
      ·linarith only[y9,o0,o4,y4,o1,y6,o8,o7,g9,un,ezr,erz,t0,y0,q4,q0]
      ·linarith only[y9,o0,o4,y4,y6,o8,o7,g9,un,ezr,erz,t0,y0,j2,q4,q0]
    ·linarith only[y9,o0,o4,y6,o2,o8,o7,ut,ez,ezr,erz,t0,y0,q3,j2,q8]
    ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
     ·linarith only[y4,y6,y8,o9,t1,az,hz.hw,t0,q4]
     ·linarith only[q3,q4]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q5,q0]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,y4,o1,o2,o8,o7,ut,erz,hz.hw,t0,y0,q3,q0,q2]
       ·linarith only[y9,o0,o4,y4,o8,o7,o6,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,y6,o2,o8,o7,o6,re,ut,ez,erz,t0,y0,q3,j6]
       ·linarith only[y9,o0,o4,y4,o8,o7,g9,un,ez,ezr,erz,hz.hw,t0,y0,q8,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,o1,y6,o2,o8,o7,ut,ezr,erz,t0,y0,q3,j1,q2]
       ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,j6]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,g9,un,ez,ezr,erz,t0,y0,q8,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
      ·linarith only[y9,o0,o4,y4,y6,y8,o8,o7,g9,un,ezr,erz,t0,y0,q8,q0]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,o1,y6,o2,o8,o7,ut,ezr,erz,t0,y0,q3,q0,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,ut,ez,ezr,erz,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,j6]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,g9,un,ez,ezr,erz,t0,y0,q8,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
      ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q0]
    ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
     ·linarith only[y4,y6,y8,o9,t1,az,hz.hw,t0,q4]
     ·linarith only[q3,q4]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q5,q0]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,y4,o1,y6,o2,o8,o7,ut,erz,t0,y0,q3,q0,q2]
       ·linarith only[y9,o0,o4,y4,o8,o7,o6,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,re,ut,erz,t0,y0,q3,j6]
       ·linarith only[y9,o0,o4,y4,o8,o7,g9,un,ez,ezr,erz,hz.hw,t0,y0,q8,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,o1,y6,o2,o8,o7,g9,un,ezr,hz.hw,t0,y0,j1,q2]
       ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,j6]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,g9,un,ez,ezr,erz,t0,y0,q8,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
      ·linarith only[y9,o0,o4,y4,y6,o8,o7,g9,un,ez,ezr,erz,t0,y0,q8,q0]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j6⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[q5,q2]
       ·linarith only[y9,o0,o4,o1,y6,o2,o8,o7,ut,ezr,erz,t0,y0,q3,q0,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,ut,ez,ezr,erz,t0,y0,q3,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,j6]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,g9,un,ez,ezr,erz,t0,y0,q8,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
       ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q2]
      ·linarith only[y9,o0,o4,y4,y6,o8,o7,o6,g9,un,ez,ezr,erz,t0,y0,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·linarith only[y9,o0,o4,y4,o1,y6,o2,h.q.ha,o8,o7,y2,ur,erz,t0,y0,q5]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q3|⟨q3,q7,j5⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[y6,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
     ·linarith only[y9,o0,o4,y5,o1,o8,o7,y3,ut,ez,kz,kwz,y0,q3,q4]
     ·rcases h.neg hz with q0|⟨q0,j1⟩
      ·rcases h.vCases with q2|⟨q2,j6,g4,f9,g5,f7⟩
       ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,j7,f1⟩|⟨j0,j3,j7,f1⟩|⟨j0,j3,j7,f1⟩|⟨j0,j3,j7,f1⟩|⟨j0,j3,j7,f1⟩
        ·linarith only[q3,j0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j8|j8
         ·rcases step53 w (0) with f2|f2
          ·linarith only[y9,o0,o4,y4,o1,o8,o7,y3,ut,y0,q3,q1,q4,q2,f2]
          ·linarith only[y9,o0,o4,h.q.hK,t1,o7,y3,ut,ay,ez,y0,q3,q1,q2,j3,j8,f2]
         ·rcases step53 w (0) with f2|f2
          ·linarith only[y9,o0,o4,y4,o1,o8,o7,y3,ut,y0,q3,q1,q4,q2,f2]
          ·linarith only[y9,o0,o4,y5,y6,o9,t1,o7,y3,ut,ez,tf,y0,q3,f2]
        ·linarith only[y9,o0,o4,y5,o9,t1,o7,y2,ut,ez,tf,y0,q3,q2,j3,j7]
        ·linarith only[y9,o0,o4,y5,o1,o9,t1,o7,ut,tf,y0,q3,q2,j3,j7,f1]
        ·linarith only[y9,o0,o4,y5,o9,t1,o7,y2,ut,ez,tf,y0,q3,q2,j3,j7]
        ·linarith only[y9,o0,o4,y5,o1,o9,t1,o7,ut,tf,y0,q3,q2,j3,j7,f1]
        ·linarith only[y9,o0,o4,y5,o9,t1,o7,ut,ez,tf,y0,q3,q2,j3,j7,f1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[y9,o0,o4,o1,o8,o7,y3,g9,tf,y0,q0,q2,f9,f7,ve]
      ·rcases h.vCases with q2|⟨q2,j6,g4,f9,g5,f7⟩
       ·linarith only[y9,o0,o4,o1,o8,o7,y3,ut,kwz,y0,q3,q1,q4,q0,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[y9,o0,o4,o1,o8,o7,y3,g9,kz,tf,y0,j1,q2,f7,ve]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases h.uCases with q4|⟨q4,q9,j9,f5,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[y6,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
       ·linarith only[q3,q4,q2]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with j0|j0
        ·linarith only[y9,o0,o4,y5,o1,h.q.hK,t1,o7,y3,kwz,y0,q7,q4,q2,j0]
        ·linarith only[y9,o0,o4,y5,o1,o9,t1,o7,y3,y0,q7,q4,q0,q2,j0]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[y6,ez,kwz,tf,q0]
      ·rcases step53 T (15) with q2|q2
       ·rcases h.neg hz with j0|⟨j0,j3⟩
        ·rcases step53 T (10) with j8|j8
         ·linarith only[y9,o0,o4,y5,o1,o8,o7,uk,tf,y0,q7,q5,q4,j9,q0,j8]
         ·linarith only[y9,o0,o4,y5,o1,o8,o7,y3,um,uk,y0,q7,q0,j0,j8]
        ·rcases splitGap53 h.modT (by decide) (3) with j8|j8
         ·linarith only[y9,o0,o4,y5,o1,o8,o7,um,kwz,y0,q7,q5,j9,q0,j0,j8]
         ·linarith only[q4,q2,j8]
       ·rcases splitGap53 h.modT (by decide) (3) with j0|j0
        ·linarith only[um,q2,j0]
        ·linarith only[y9,o0,o4,y5,o1,o8,o7,y3,um,uk,kwz,y0,q7,q0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y3:=h.pay.pos;have y5:=h.q.he.2;have o0:=h.q.hL;have o1:=h.q.hi;have o4:=h.q.hX;have o7:=h.cz;have o9:=h.b0;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f3,f0⟩|⟨f3,f0⟩
  ·rcases h.fix with q3|⟨q3,q7,j5⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q4|q4
     ·linarith only[o0,o4,y5,o1,o9,t1,o7,y3,g9,un,uv,av,cm,hg,f0,q1,q4]
     ·linarith only[o0,o4,y5,o1,o9,t1,o7,y3,g9,un,uv,cm,hg,f3,f0,q4]
    ·rcases more (by omega) with q4|q4
     ·linarith only[o0,o4,y5,o1,h.q.ha,o9,t1,o7,y3,ut,av,cm,hg,f3,f0,q3,q4]
     ·linarith only[o0,o4,y5,o1,o9,t1,o7,y3,g9,un,uv,cm,hg,f3,f0,q4]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases hf with q4|q4
     ·rcases more (by omega) with q0|q0
      ·linarith only[o0,o4,y5,o1,h.q.ha,o9,t1,o7,y3,av,cm,hg,f0,q3,q7,q4,q0]
      ·linarith only[o0,o4,y5,o1,o9,t1,o7,y3,um,cm,hg,f3,f0,q3,q7,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[o0,o4,y5,o1,h.q.hv.1,h.q.ha,o9,t1,o7,y3,av,cm,hg,f3,f0,q3,q0]
      ·linarith only[o0,o4,y5,o1,o9,t1,o7,y3,um,cm,hg,f3,f0,q3,q7,q0]
  ·linarith only[o0,o4,o1,o9,t1,o7,y3,ut,uv,cm,hg,ie,gr,her,f3,f0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y3:=h.pay.pos;have y5:=h.q.he.2;have y9:=h.q.hc;have o1:=h.q.hi;have o7:=h.cz;have o8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[y9,y5,o1,h.q.hv.1,h.q.ha,o8,o7,y3,g9,av,hg,hk,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[y9,y5,o1,o8,o7,y3,g9,un,uv,hg,hk,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[y9,y5,o1,h.q.hv.1,h.q.ha,o8,o7,y3,g9,av,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[y9,y5,o1,o8,o7,y3,g9,un,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[y9,y5,o1,h.q.hv.1,h.q.ha,o8,o7,y3,g9,av,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[y9,y5,o1,o8,o7,y3,g9,un,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
   ·linarith only[y9,o1,h.q.hs,o8,o7,y3,g9,ur,ue,hk,hs,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[o1,h.q.hs,o8,o7,y3,g9,re,un,av,cm,hk,hs,rv,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[y5,o1,o8,o7,y3,g9,un,uv,cm,hk,hs,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q4|⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9⟩
     ·linarith only[q6,q4]
     ·linarith only[o1,h.q.hs,o8,o7,y3,g9,ur,ue,hk,hs,rv,xmu,q6,y,q1,q5,q9]
     ·linarith only[o1,h.q.hs,o8,o7,y3,g9,ur,ue,hk,hs,rv,xmu,y,q1,q5,q4,q9]
     ·linarith only[o1,h.q.hs,o8,o7,y3,g9,ur,ue,cm,hk,hs,rv,xmu,y,q1,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y2:=h.pay.floor;have y3:=h.pay.pos;have y4:=h.q.he.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o3:=h.q.ha;have o4:=h.q.hX;have o7:=h.cz;have o8:=h.bi;have o9:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f4⟩|⟨q6,f4⟩|⟨q6,f4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y6,y8,o3,o9,h.so,hg,hw,high.eq,wax0]
   ·linarith only[y6,y8,o3,o9,h.so,hg,hw,high.eq,wax0]
   ·linarith only[y9,o4,y6,o9,h.so,o7,y3,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y9,o0,o4,y4,o1,y6,o9,o7,y3,g9,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[y9,o1,y6,o9,o7,y3,g9,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q3|q3
    ·linarith only[y9,o0,y6,o3,o9,o7,y3,g9,av,hg,ie,la,high.eq,wax0,wax1,wax2,q3]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q8,g1,g2⟩
     ·rcases h.uCases with q4|⟨q4,q9,j9,f5,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
       ·linarith only[y5,q3,q0]
       ·rcases step53 a (0) with q2|q2
        ·linarith only[y9,o0,o1,o8,o7,y3,g9,high.eq,q6,wax0,wax1,wax2,q3,q1,q4,q0,q2]
        ·linarith only[y9,o0,o1,o9,h.so,o7,y3,g9,hg,high.eq,wax0,wax1,wax2,q1,q4,q0,q2]
      ·linarith only[y9,o0,y5,o1,o9,h.so,o7,y3,um,hg,high.eq,wax0,wax1,wax2,q1,q9,j9]
     ·linarith only[y9,o0,y5,o1,o9,h.so,o7,y3,g9,hg,high.eq,wax0,wax1,wax2,q1,q5,g2]
   ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j5,j4⟩|⟨q3,q7,j5,j4⟩|⟨q3,q7,j5,j4,f6⟩|⟨q3,q7,j5,j4,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q3,q1]
     ·linarith only[y9,o4,y4,o1,o8,o7,y2,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q5]
    ·rcases h.high72 high with ⟨q1,q5⟩|q1|⟨q1,q5,j2⟩|⟨q1,q5,j2⟩
     ·linarith only[q3,q1]
     ·rcases h.vCases with q4|⟨q4,q9,j9,f5,g0,g8⟩
      ·linarith only[y9,o4,o1,o8,o7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,j4,q1,q4]
      ·linarith only[y9,o4,y5,o1,o8,o7,g9,high.eq,high.w2,q6,wax0,wax1,wax2,j4,q1,q4,g8]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
      ·rcases step53 p (378) with q0|q0
       ·linarith only[y5,y6,y8,high.eq,q6,wax0,q7,j2,q4,q0]
       ·linarith only[y9,o4,y6,o3,o8,o7,ut,hg,high.eq,high.w2,wax0,wax1,wax2,q3,j5,q4,q0]
      ·linarith only[y9,o4,o1,o8,o7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q7,j5,j2,q4]
     ·rcases step53 p (378) with q4|q4
      ·linarith only[y9,o4,y5,y8,o8,o7,ut,high.eq,q6,wax0,wax1,wax2,q3,q7,j5,j2,q4]
      ·rcases h.vCases with q0|⟨q0,j1,g6,g3,g7,f8⟩
       ·rcases step53 b (0) with q2|q2
        ·rcases step53 i (0) with j0|j0
         ·linarith only[y9,o4,o3,o7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,j5,j2,q0,q2,j0]
         ·linarith only[y9,o4,y5,o3,o7,ut,high.eq,q6,wax0,wax1,wax2,q3,q7,q4,q0,q2,j0]
        ·linarith only[y9,o4,y5,o3,o8,o7,ut,high.eq,q6,wax0,wax1,wax2,q3,q7,q4,q0,q2]
       ·linarith only[y5,o1,high.w2,q5,q0,j1]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q8,g1,g2⟩
     ·rcases h.high72 high with ⟨q4,q9⟩|q4|⟨q4,q9,j9⟩|⟨q4,q9,j9⟩
      ·linarith only[q3,q4]
      ·linarith only[y9,o4,y5,o8,o7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,j4,q1,q4]
      ·linarith only[y9,o4,o3,o8,o7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,q1,q9,j9]
      ·linarith only[y9,o4,y5,o3,o8,o7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,q1,j9]
     ·linarith only[y5,o1,high.w2,j5,q1,q5]
    ·linarith only[y9,o4,y4,y6,o8,o7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,j4]
    ·linarith only[y9,o4,y4,y6,o8,o7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,j4]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y9,o0,o4,y6,y8,o8,o7,y2,ut,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[y9,o0,o4,y6,y8,o8,o7,y2,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,o4,y4,o1,y6,o9,o7,y3,ut,av,lm,la,high.eq,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,o4,y4,o1,y6,o9,o7,y3,ut,av,lm,la,high.eq,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,o4,y4,o1,o9,o7,y3,g9,un,av,lm,la,high.eq,high.w2,q6,f4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalF128Save72
section ProofsLocalF256Price72
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x359textrar2:Rules53 .f 256 ⟨10068064862,1407499202,-16184286548,631282750,11575313039,-12206595389,-611244823,0,1015828800,40000000120,548203406,986766321,-6910913823,10,615478432,718944077,76405602⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y2:=h.pay.floor;have y3:=h.pay.pos;have y4:=h.q.he.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o2:=h.q.hr;have o4:=h.q.hX;have o6:=h.limit;have o7:=h.cz;have o8:=h.bi;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y9,o8,o7,y3,g9,h.oddLimit,re,un,ue,yn,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
   ·linarith only[y4,y6,y8,h.b0,t1,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,y2,av,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩
    ·rcases h.cash67 with q4|⟨q4,q9⟩
     ·linarith only[q1,q4]
     ·linarith only[y9,o0,o4,y4,y6,y8,o8,o7,av,ezr,erz,az,t0,y0,q3,q9]
    ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ez,t0,y0,q3,q1,q5]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
     ·linarith only[q1,q4]
     ·linarith only[q5,q4]
     ·linarith only[y9,o0,o4,y6,o2,o8,o7,g9,un,ezr,erz,t0,y0,j2,q8,q4]
     ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q4]
     ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q9]
     ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,j2,q4]
     ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q4]
     ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q4]
    ·rcases h.zero67 with q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
     ·linarith only[q1,q4]
     ·linarith only[q5,q4]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,g9,un,ezr,t0,y0,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,o8,o7,o6,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,re,ut,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,ut,ez,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ezr,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q8,q9,q0]
      ·linarith only[y9,o0,o4,y4,y8,o2,o8,o7,o6,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,j1]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,ut,erz,hz.hw,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
     ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,ut,erz,hz.hw,t0,y0,q1,q8,q4]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,y8,o2,o8,o7,o6,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,j1]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,ut,erz,hz.hw,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,y8,o8,o7,o6,ut,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,j1]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
    ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,ut,ez,erz,t0,y0,q1,j2,q8]
    ·rcases h.zero67 with q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
     ·linarith only[q1,q4]
     ·linarith only[q5,q4]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y4,y8,o2,o8,o7,g9,un,ezr,t0,y0,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,o6,ut,ez,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o8,o7,o6,g9,un,ezr,erz,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q4,q9,q0]
      ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,o6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ez,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
     ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q4]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,y8,o8,o7,o6,ut,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ez,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ez,hz.hw,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o8,o7,o6,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
     ·linarith only[q1,q4]
     ·linarith only[q5,q4]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,g9,un,ezr,t0,y0,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,o6,ut,ez,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,ut,ez,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o8,o7,o6,re,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o8,o7,o6,re,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q8,q9,q0]
      ·linarith only[y9,o0,o4,y4,y6,o2,o8,o7,o6,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ez,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
     ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q4]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o8,o7,o6,re,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ez,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,ez,hz.hw,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[y9,o0,o4,y8,o2,o8,o7,ut,ez,ezr,t0,y0,q1,q8,q4,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o8,o7,o6,re,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0,j1]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,ut,erz,t0,y0,q1,q8,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
      ·linarith only[y9,o0,o4,y4,y6,y8,o2,o8,o7,o6,ut,erz,t0,y0,q1,q0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with q3|⟨q3,q7,j5⟩
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
     ·linarith only[y6,ez,kwz,tf,q4]
     ·rcases h.vCases with q0|⟨q0,j1,g6,g3,g7,f8⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
       ·linarith only[y9,o0,o4,y5,h.q.hK,o8,o7,y3,ut,ez,y0,q3,q1,q0,q2]
       ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,j7,f1⟩|⟨j0,j3,j7,f1⟩|⟨j0,j3,j7,f1⟩|⟨j0,j3,j7,f1⟩|⟨j0,j3,j7,f1⟩
        ·linarith only[q3,j0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j8|j8
         ·rcases step53 w (0) with f2|f2
          ·linarith only[y9,o0,o4,y4,o1,o8,o7,y3,ut,y0,q3,q4,q0,q2,f2]
          ·linarith only[y9,o0,o4,y6,y8,t1,o7,y3,ut,ay,ez,tf,y0,q3,j3,j8,f2]
         ·rcases step53 w (0) with f2|f2
          ·linarith only[y9,o0,o4,o1,o8,t1,o7,y3,ut,y0,q3,q4,q0,q2,f2]
          ·linarith only[y9,o0,o4,y5,y6,o8,t1,o7,y3,ut,ez,tf,y0,q3,f2]
        ·linarith only[y9,o0,o4,y6,y8,o8,t1,o7,y2,ut,ez,tf,y0,q3,j3,j7]
        ·linarith only[y9,o0,o4,y6,y8,o8,t1,o7,ut,ez,tf,y0,q3,j3,j7,f1]
        ·linarith only[y9,o0,o4,y6,y8,o8,t1,o7,y2,ut,ez,tf,y0,q3,j3,j7]
        ·linarith only[y9,o0,o4,y6,y8,o8,t1,o7,ut,ez,tf,y0,q3,j3,j7,f1]
        ·linarith only[y9,o0,o4,y6,y8,o8,t1,o7,ut,ez,tf,y0,q3,j3,j7,f1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[y9,o0,o4,o1,o8,o7,y3,g9,tf,y0,q1,q0,g3,f8,ve]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
     ·linarith only[y5,y6,tf,q5,q4]
     ·rcases h.vCases with q0|⟨q0,j1,g6,g3,g7,f8⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
       ·linarith only[y9,o0,o4,y5,o1,o8,o7,y3,ut,y0,q3,q1,q5,q0,q2]
       ·linarith only[y9,o0,o4,o1,o8,o7,y3,ut,kwz,y0,q3,q1,q4,q0,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (32) with q2|q2
       ·linarith only[tf,q5,q0,ve,q2]
       ·linarith only[y9,o0,o4,o1,o8,o7,y3,g9,kz,y0,q5,q0,f8,ve,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases h.uCases with q4|⟨q4,q9,j9,f5,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
      ·linarith only[y6,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
       ·linarith only[q3,q4,q2]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with j0|j0
        ·linarith only[y9,o0,o4,y5,o8,t1,o7,y3,ez,kwz,y0,q7,q4,q2,j0]
        ·linarith only[y9,o0,o4,y5,o1,o8,t1,o7,y3,y0,q7,q4,q0,q2,j0]
     ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
      ·linarith only[y6,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q2|q2
       ·linarith only[y9,o0,o4,y5,o8,o7,uk,ez,tf,y0,q7,q5,q4,j9,q0,q2]
       ·rcases h.neg hz with j0|⟨j0,j3⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j8|j8
         ·linarith only[um,q2,j8]
         ·linarith only[y9,o0,o4,y5,o8,o7,y3,uk,ez,tf,y0,q7,q4,j0,j8]
        ·linarith only[y9,o0,o4,y5,o8,o7,y3,um,ez,kwz,y0,q7,q5,j9,q0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pos;have o0:=h.q.hL;have o4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f3,f0⟩|⟨f3,f0⟩
  ·rcases h.fix with q3|⟨q3,q7,j5⟩
   ·rcases hf with q1|q1
    ·linarith only[o0,o4,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,hg,ie,lf,f0,q3,q1]
    ·linarith only[o0,o4,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,y3,ut,cm,hg,ie,f3,f0,q3,q1]
   ·rcases hf with q1|q1
    ·linarith only[o0,o4,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,y3,h.pay.floor,av,uk,cm,hg,ie,f0,j5,q1]
    ·linarith only[o0,o4,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,y3,av,cm,hg,ie,f3,f0,q3,q1]
  ·linarith only[o0,o4,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,y3,um,ut,cm,hg,ie,ef,gr,f0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y3:=h.pay.pos;have y4:=h.q.he.1;have y6:=h.q.hv.1;have y9:=h.q.hc;have o1:=h.q.hi;have o2:=h.q.hr;have o7:=h.cz;have o8:=h.bi;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o2;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[y9,y4,y6,h.q.ha,o8,t1,o7,y3,g9,av,hg,ie,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[y9,y4,o1,o8,t1,o7,y3,um,ut,hg,ie,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[y9,y4,y6,h.q.ha,o8,t1,o7,y3,g9,av,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[y9,y4,o1,o8,t1,o7,y3,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[y9,y4,y6,h.q.ha,o8,t1,o7,y3,g9,av,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[y9,y4,o1,o8,t1,o7,y3,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·linarith only[y9,y4,o1,o2,o8,t1,o7,y3,g9,ur,ie,hs,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[y4,y6,h.q.ha,o8,t1,o7,y3,g9,av,cm,ie,hs,hX,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[y4,o1,o8,t1,o7,y3,um,ut,cm,ie,hs,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q4|⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9⟩
     ·linarith only[q6,q4]
     ·linarith only[y4,o1,o2,o8,t1,o7,y3,g9,ur,ie,hs,xmu,q6,y,q1,q5,q9]
     ·linarith only[y4,o1,o2,o8,t1,o7,y3,g9,ur,ie,hs,xmu,y,q1,q5,q4,q9]
     ·linarith only[y4,o1,o2,o8,t1,o7,y3,g9,ur,cm,ie,hs,xmu,y,q3,q1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y2:=h.pay.floor;have y3:=h.pay.pos;have y4:=h.q.he.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o3:=h.q.ha;have o4:=h.q.hX;have o7:=h.cz;have o8:=h.bi;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f4⟩|⟨q6,f4⟩|⟨q6,f4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y6,y8,o3,h.b0,t1,hg,hw,high.eq,wax0]
   ·linarith only[y6,y8,o3,h.b0,t1,hg,hw,high.eq,wax0]
   ·linarith only[y9,o4,y6,o3,h.b0,t1,o7,y3,g9,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y9,o0,o4,y4,y6,o3,o8,t1,o7,y3,g9,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[y9,y4,y6,o3,o8,t1,o7,y3,g9,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
    ·linarith only[y9,o0,y6,o3,t1,o7,y3,g9,av,hg,ie,la,high.eq,wax0,wax1,wax2,q3]
    ·rcases h.uCases with q1|⟨q1,q5,j2,q8,g1⟩
     ·rcases h.highCash64 high with ⟨q4,q9⟩|q4|⟨q4,q9,j9,f5⟩|⟨q4,q9,j9,f5⟩
      ·linarith only[y9,o0,y4,o1,o8,t1,o7,y3,ie,q6,wax0,wax1,wax2,q3,q1,q4]
      ·linarith only[y9,o0,y4,o1,o8,o7,y3,g9,ie,high.eq,q6,wax0,wax1,wax2,q3,q1,q4]
      ·linarith only[y9,o0,y4,o1,o8,t1,o7,y3,g9,hg,ie,high.eq,wax0,wax1,wax2,q1,q9]
      ·linarith only[y9,o0,y5,y6,h.b0,t1,o7,g9,y2,hg,ie,high.eq,wax0,wax1,wax2,q1,j9]
     ·linarith only[y9,o0,y4,o8,t1,o7,y3,um,uv,hg,ie,high.eq,wax0,wax1,wax2,q5,j2]
   ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j5,j4⟩|⟨q3,q7,j5,j4⟩|⟨q3,q7,j5,j4,f6⟩|⟨q3,q7,j5,j4,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q3,q1]
     ·linarith only[y9,o4,y4,y6,o8,o7,y2,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q5]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q4|q4
      ·linarith only[y6,y8,o3,hg,lm,high.eq,q7,q4]
      ·rcases step53 p (798) with q0|q0
       ·linarith only[y5,y6,y8,high.eq,q6,wax0,q7,j4,q1,q0]
       ·rcases h.vCases with q2|⟨q2,j6,g4,f9,g5,f7⟩
        ·rcases step53 k (213) with j0|j0
         ·linarith only[y9,o4,o8,o7,ut,high.eq,q6,wax0,wax1,wax2,q3,j5,q1,q4,q0,q2,j0]
         ·linarith only[y9,o4,y8,o3,o8,o7,ut,q6,wax0,wax1,wax2,q3,j4,q1,q4,q2,j0]
        ·linarith only[y5,y8,hg,high.eq,high.w2,q1,q2,j6]
     ·rcases h.highCash64 high with ⟨q4,q9⟩|q4|⟨q4,q9,j9,f5⟩|⟨q4,q9,j9,f5⟩
      ·linarith only[q3,q4]
      ·linarith only[y9,o4,y4,o1,o8,o7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,j4,q1,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
       ·linarith only[ay,q9,q0]
       ·rcases step53 p (829) with q2|q2
        ·linarith only[y9,o4,y6,o8,o7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q7,q1,f5,q2]
        ·linarith only[y9,o4,y4,o1,o8,o7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q7,q9,q2]
      ·linarith only[y9,o4,o1,o8,o7,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q7,j5,q1,f5]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q8,g1,g2⟩
     ·linarith only[y9,o4,y5,o3,o8,o7,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,j4,q1]
     ·linarith only[y5,o1,high.w2,j5,q1,q5]
    ·linarith only[y9,o4,y4,y6,o8,o7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,j4]
    ·linarith only[y9,o4,y4,y6,o8,o7,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q7,j4]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j5,j4⟩|⟨q3,q7,j5,j4⟩|⟨q3,q7,j5,j4,f6⟩|⟨q3,q7,j5,j4,f6⟩
     ·linarith only[y9,o0,o4,y4,y6,o8,o7,y2,av,ie,lm,high.eq,high.w2,q6,wax0,y7,q7]
     ·linarith only[y9,o0,o4,y4,y6,o8,o7,ut,ie,high.eq,high.w2,q6,wax0,y7,q3,q7,j4]
     ·linarith only[y9,o0,o4,o1,o8,o7,ut,ie,lm,high.w2,high.w5,q6,wax0,y7,q3,q7,j4]
     ·linarith only[y9,o0,o4,y4,y6,o8,o7,ut,ie,lm,high.eq,q6,wax0,y7,q3,q7,j4]
     ·linarith only[y9,o0,o4,y4,y6,o8,o7,ut,ie,lm,high.eq,q6,wax0,y7,q3,q7,j4]
    ·linarith only[y9,o0,o4,y4,y6,o8,o7,g9,y2,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,o4,y4,o1,o3,o8,t1,o7,y3,g9,av,ie,lm,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,o4,y4,o1,o3,o8,t1,o7,y3,g9,av,ie,lm,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,o4,y4,o8,o7,y3,g9,un,av,ie,lm,la,high.eq,high.w2,q6,f4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalF256Price72
