import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofF12863x169y0r1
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
theorem pay71PriceProofF12863x169y0r1:Rules53 .f 128 ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o3:=h.pay.floor;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o9,t2,o7,h.q.hs,t9,t8,o4,o1,re,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q0|⟨q0,q7,j1⟩
   ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩
    ·exfalso;linarith only[q0,q2]
    ·linarith only[o9,t1,t5,o7,o8,t9,t8,t7,re,ut,rb,ez,t0,y0,q0,q6]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o9,t1,t5,o7,t3,t9,t8,ut,ez,erz,t0,y0,q0,j6,j0,q1]
     ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q1]
     ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,o1,ut,ezr,t0,y0,q1,q8]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,ut,hz.hw,t0,y0,q0,j6,q1]
     ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,ut,ezr,hz.hw,t0,y0,q0,q1]
     ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q1]
    ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
     ·exfalso;linarith only[o5,o7,o8,h.b0,w1,az,hz.hw,t0,q1]
     ·exfalso;linarith only[q0,q1]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,t3,t9,t8,re,ut,ez,ezr,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,ut,ez,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,t0,y0,q0,j0,j2,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,t7,ut,erz,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,ut,erz,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,t7,ut,erz,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
      ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,ut,erz,t0,y0,q0,j0,q4]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,t7,ut,erz,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,ut,erz,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,t7,ut,erz,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,t3,t9,t8,re,ut,ez,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,t0,y0,q0,q3,j3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,ut,ez,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
    ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,erz,t0,y0,q0,j6,j0]
    ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
     ·exfalso;linarith only[o5,o7,o8,h.b0,w1,az,hz.hw,t0,q1]
     ·exfalso;linarith only[q0,q1]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,t3,t9,t8,re,ut,ezr,erz,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,t0,y0,q0,q3,j3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,ut,ez,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,t0,y0,q0,j0,j2,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q3]
      ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,hz.hw,t0,y0,q0,j0,q4]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q3]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q3]
    ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
     ·exfalso;linarith only[o5,o7,o8,h.b0,w1,az,hz.hw,t0,q1]
     ·exfalso;linarith only[q0,q1]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,t3,t9,t8,re,ut,ez,ezr,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,ut,ez,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,t0,y0,q0,j0,j2,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
      ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,hz.hw,t0,y0,q0,j0,q4]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,re,ut,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o7,o8,t3,t9,t8,t7,re,ut,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q6,q3]
       ·linarith only[o9,t1,t5,o7,t3,t9,t8,re,ut,ez,t0,y0,q0,j0,q4,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,j3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,ut,ez,hz.hw,t0,y0,q0,j0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
       ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,t7,ut,ez,hz.hw,t0,y0,q0,q3]
   ·rcases h.cash67 with q2|⟨q2,q6⟩
    ·exfalso;linarith only[q0,q2]
    ·linarith only[o9,t1,t5,o5,o7,o8,t3,t9,t8,o3,ezr,erz,az,t0,y0,q6]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q0|⟨q0,q7,j1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
    ·exfalso;linarith only[o7,ez,kwz,tf,q2]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
     ·linarith only[o9,t1,t5,o6,o7,h.q.hK,t9,t8,o4,ut,ez,kwz,y0,q0,q1]
     ·rcases h.zeros60 with ⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩
      ·exfalso;linarith only[q0,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·rcases h.vCases with j4|⟨j4,g7,g8,g9,y1,y2⟩
        ·rcases step53 w (0) with j5|j5
         ·linarith only[o9,t1,t5,t2,h.q.hK,t9,t8,o4,ut,y0,q0,q2,q1,j4,j5]
         ·linarith only[o9,t1,t5,o7,o8,w1,t8,o4,ut,ay,ez,tf,y0,q0,j2,q3,j5]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j4
         linarith only[o9,t1,t5,t2,t9,t8,o4,o1,kz,kwz,y0,q2,j4,y2,ve]
       ·rcases step53 w (0) with j4|j4
        ·rcases h.vCases with j5|⟨j5,y3,y4,y5,y6,y8⟩
         ·linarith only[o9,t1,t5,t2,h.q.hK,t9,t8,o4,ut,y0,q0,q2,q1,j4,j5]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j5
          exfalso;linarith only[ya,q3,y3]
        ·linarith only[o9,t1,t5,o6,o7,t9,w1,t8,o4,ut,ez,tf,y0,q0,j4]
      ·linarith only[o9,t1,t5,o7,t9,w1,t8,o4,o3,ut,ez,tf,y0,q0,j2,j9]
      ·linarith only[o9,t1,t5,o6,o7,t9,w1,t8,ut,ez,tf,y0,q0,j2,j9,f0]
      ·linarith only[o9,t1,t5,o7,t9,w1,t8,o4,o3,ut,ez,tf,y0,q0,j2,j9]
      ·linarith only[o9,t1,t5,o6,o7,t9,w1,t8,ut,ez,tf,y0,q0,j2,j9,f0]
      ·linarith only[o9,t1,t5,o6,o7,t9,w1,t8,ut,ez,tf,y0,q0,j2,j9,f0]
   ·rcases h.cash67 with q2|⟨q2,q6⟩
    ·exfalso;linarith only[q0,q2]
    ·rcases h.uCases with q1|⟨q1,q8,f2,f6,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
      ·exfalso;linarith only[o7,ez,kwz,tf,q4]
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·exfalso;linarith only[q0,q1,q3]
       ·linarith only[o9,t1,t5,o6,t2,o7,t9,w1,t8,o4,kwz,y0,q1,q4,q3]
     ·linarith only[o9,t1,t5,o6,t9,t8,o4,uk,ez,kwz,tf,y0,q7,q6,q1,f2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j8⟩|⟨f1,j8⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,lf,j8,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,f1,j8,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,ef,gr,her,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pos;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o9:=h.q.hc;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,o7,h.q.ha,t9,w1,t8,o4,ut,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o9,o6,o7,t9,w1,t8,o4,um,ut,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,o7,h.q.ha,t9,w1,t8,o4,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,o7,t9,w1,t8,o4,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,o7,h.q.ha,t9,w1,t8,o4,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,o7,t9,w1,t8,o4,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[o9,o7,t9,w1,t8,o4,re,ut,ur,ue,hk,hs,q5,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o6,o7,h.q.ha,t9,w1,t8,o4,h.pay.pole.1,av,cm,hk,hs,hX,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q2|⟨q2,q6⟩
    ·linarith only[o6,o7,t9,w1,t8,o4,um,ut,cm,ie,hk,lmu,xmu,q5,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·exfalso;linarith only[q5,q1]
     ·linarith only[o7,t9,w1,t8,o4,re,ut,ur,ue,hk,hs,xmu,q5,y,q2,q6,q8]
     ·linarith only[o7,t9,w1,t8,o4,re,ut,ur,ue,hk,hs,xmu,y,q2,q6,q1,q8]
     ·linarith only[o7,t9,w1,t8,o4,re,ut,ur,ue,cm,hk,hs,xmu,y,q2,q6,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o3:=h.pay.floor;have o4:=h.pay.pos;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o7,o8,t4,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o7,o8,t4,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[o9,t5,o6,o7,h.so,t8,o4,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o9,t1,t5,o6,t2,o7,t4,t9,t8,o4,o1,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[o9,o6,t2,o7,t4,t9,t8,o4,o1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
    ·linarith only[o9,t1,o6,o7,o8,t4,t8,o4,o1,av,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.uCases with q2|⟨q2,q6,j6,j0,f9⟩
     ·rcases step53 a (0) with q1|q1
      ·linarith only[o9,t1,h.q.he.1,t2,t9,t8,o4,o1,av,high.eq,q5,wax0,wax1,wax2,q0,q2,q1]
      ·rcases step53 k (83) with q4|q4
       ·linarith only[o9,t1,o7,t9,h.so,t8,o4,o1,ie,q5,wax0,wax1,wax2,q0,q2,q4]
       ·rcases h.vCases with q3|⟨q3,j3,f3,f4,y9,o0⟩
        ·linarith only[o9,t1,t2,t9,t8,o4,o1,high.eq,q5,wax0,wax1,wax2,q0,q2,q1,q4,q3]
        ·linarith only[o9,t1,t2,t9,t8,o4,o1,ie,high.eq,q5,wax0,wax1,wax2,q0,q2,q3,j3]
     ·rcases step53 r (91) with q1|q1
      ·rcases h.cash67 with q4|⟨q4,j2⟩
       ·exfalso;linarith only[q6,q4]
       ·rcases step53 T (2) with q3|q3
        ·linarith only[o9,t1,o6,o7,t9,h.so,t8,um,hg,high.eq,wax0,wax1,wax2,j6,q1,j2,q3]
        ·linarith only[o9,t1,o6,o7,t9,h.so,t8,o4,um,hg,high.eq,wax0,wax1,wax2,j6,q1,q3]
      ·linarith only[o9,t1,o6,t2,o7,t9,h.so,t8,o4,um,q5,wax0,wax1,wax2,q6,q1]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9,f5⟩|⟨q0,q7,j1,q9,f5⟩
    ·rcases h.cash67 with q2|⟨q2,q6⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[o9,t5,o6,o7,t9,t8,o3,av,ie,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q6]
    ·rcases step53 p (373) with q2|q2
     ·linarith only[o9,t5,o6,o7,t9,t8,ut,ie,high.eq,q5,wax0,wax1,wax2,q0,j1,q9,q2]
     ·linarith only[o9,t5,o6,o7,t4,t9,t8,ut,lm,high.w2,q5,wax0,wax1,wax2,q0,j1,q2]
    ·linarith only[o9,t5,o6,o8,t9,t8,ut,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q0,q7,q9]
    ·linarith only[o9,t5,o6,o7,t9,t8,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q7,q9]
    ·linarith only[o9,t5,o7,o8,t9,t8,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q7,q9]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9,f5⟩|⟨q0,q7,j1,q9,f5⟩
     ·linarith only[o9,t1,t5,o6,o7,t9,t8,o3,av,ie,lm,high.eq,high.w2,q5,wax0,y7,q7]
     ·linarith only[o9,t1,t5,o7,o8,t4,t9,t8,ut,high.eq,high.w2,q5,wax0,y7,q0,j1,q9]
     ·linarith only[o9,t1,t5,o6,t9,t8,ut,ie,lm,high.eq,high.w2,q5,wax0,y7,q0,q7,q9]
     ·linarith only[o9,t1,t5,o7,o8,t9,t8,ut,ie,lm,high.eq,q5,wax0,y7,q0,q7,q9]
     ·linarith only[o9,t1,t5,o6,o7,t9,t8,ut,ie,lm,high.eq,q5,wax0,y7,q0,q7,q9]
    ·linarith only[o9,t1,t5,o6,o7,t9,t8,o1,o3,av,ie,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t2,o7,t4,t9,t8,o4,o1,av,lm,la,high.eq,q5,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t2,o7,t4,t9,t8,o4,o1,av,lm,la,high.eq,q5,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t2,o7,t4,t9,t8,o4,o1,av,lm,la,high.eq,q5,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x169y0r1
section ProofsLocalPay71PriceProofF12863x223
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
theorem pay71PriceProofF12863x223:Rules53 .f 512 ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have w0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o9,t2,o7,t3,w0,t8,o4,o1,un,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exfalso;linarith only[o5,o7,o8,w0,h.so,az,hz.hw,t0,q0]
   ·rcases h.cash67 with q2|⟨q2,q6⟩
    ·exfalso;linarith only[q0,q2]
    ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,h.pay.floor,av,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·exfalso;linarith only[q2,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,w0,t8,av,ezr,erz,az,t0,y0,q0,q8]
    ·linarith only[o9,t1,t5,o7,o8,t3,w0,t8,t7,ut,ez,t0,y0,q0,q2,q6]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o9,t1,t5,o7,o8,w0,t8,ut,ez,ezr,hz.hw,t0,y0,q2,j0,q1]
     ·rcases step53 r (85) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
       ·linarith only[o9,t1,t5,o5,o7,w0,t8,t7,ut,ez,erz,t0,y0,q2,q1,q3]
       ·exfalso;linarith only[o5,q4,q3]
      ·linarith only[o9,t1,t5,o5,o7,w0,t8,h.pay.floor,ut,ez,hz.hw,t0,y0,q2,q1,q4]
     ·linarith only[o9,t1,t5,o7,o8,t3,w0,t8,t7,ut,ezr,t0,y0,q2,q1,q8]
     ·linarith only[o9,t1,t5,o5,o7,o8,w0,t8,ut,az,hz.hw,t0,y0,q2,j6,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,w0,t8,t7,ut,ezr,hz.hw,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,w0,t8,t7,ut,ezr,hz.hw,t0,y0,q2,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o9,t1,t5,o5,t3,w0,t8,t7,ut,ez,ezr,t0,y0,q2,j0,q1]
     ·linarith only[o9,t1,t5,o7,o8,t3,w0,t8,t7,ut,erz,t0,y0,q2,j0,q8]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,ut,erz,t0,y0,q2,j0,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,t7,ut,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,t7,ut,erz,t0,y0,q2,q1]
    ·linarith only[o9,t1,t5,o7,o8,w0,t8,ut,ez,erz,az,t0,y0,q2,j6,j0]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o9,t1,t5,o5,o7,w0,t8,t7,ut,ez,erz,t0,y0,q2,j0,q1]
     ·linarith only[o9,t1,t5,o7,o8,t3,w0,t8,t7,ut,erz,t0,y0,q2,q1,q8]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,ut,erz,t0,y0,q2,j0,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,t7,ut,hz.hw,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,t7,ut,erz,t0,y0,q2,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o9,t1,t5,o5,o7,w0,t8,t7,ut,ez,erz,t0,y0,q2,j0,q1]
     ·linarith only[o9,t1,t5,o7,o8,t3,w0,t8,t7,ut,erz,t0,y0,q2,q1,q8]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,ut,erz,t0,y0,q2,j0,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,t7,ut,hz.hw,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,o5,o7,o8,t3,w0,t8,t7,ut,erz,t0,y0,q2,q1]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with q0|⟨q0,q7,j1⟩
   ·rcases h.neg hz with q2|⟨q2,q6⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
     ·exfalso;linarith only[o7,ez,kwz,tf,q1]
     ·rcases h.vCases with q4|⟨q4,j2,j9,f0,g1,f7⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
       ·linarith only[o9,t1,t5,o6,w0,h.so,t8,o4,ut,ez,kwz,y0,q0,q4,q3]
       ·linarith only[o9,t1,t5,t2,w0,h.so,t8,o4,ut,kwz,y0,q0,q1,q4,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[o9,t1,t5,t2,w0,t8,o4,o1,tf,y0,q2,q4,f0,f7,ve]
    ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
     ·exfalso;linarith only[o6,o7,tf,q6,q1]
     ·rcases h.vCases with q4|⟨q4,j2,j9,f0,g1,f7⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
       ·linarith only[o9,t1,t5,o6,w0,t8,o4,ut,ez,kwz,y0,q0,q2,q4,q3]
       ·linarith only[o9,t1,t5,t2,w0,t8,o4,ut,kwz,y0,q0,q2,q1,q4,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       rcases splitGap53 h.q.hp (by decide) (64) with q3|q3
       ·exfalso;linarith only[tf,q6,q4,ve,q3]
       ·linarith only[o9,t1,t5,t2,w0,t8,o4,o1,kz,y0,q6,q4,f7,ve,q3]
   ·rcases h.cash67 with q2|⟨q2,q6⟩
    ·exfalso;linarith only[q0,q2]
    ·rcases h.uCases with q1|⟨q1,q8,f2,f6,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q4|q4
      ·exfalso;linarith only[o7,ez,kwz,tf,q4]
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·exfalso;linarith only[q0,q1,q3]
       ·linarith only[o9,t1,t5,o6,t2,w0,h.so,t8,o4,kwz,y0,q7,q1,q4,q3]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q4|q4
      ·exfalso;linarith only[o7,ez,kwz,tf,q4]
      ·rcases step53 T (10) with q3|q3
       ·rcases step53 w (0) with j4|j4
        ·linarith only[o9,t1,t5,t2,w0,t8,uk,tf,y0,q7,q6,q1,f2,q4,q3,j4]
        ·linarith only[o9,t1,t5,o6,w0,t8,o4,uk,ez,tf,y0,q7,q6,q1,f2,j4]
       ·rcases h.neg hz with j4|⟨j4,g7⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j5|j5
         ·exfalso;linarith only[um,q3,j5]
         ·linarith only[o9,t1,t5,o6,t2,w0,t8,o4,um,uk,y0,q7,q4,j4,j5]
        ·linarith only[o9,t1,t5,o6,t2,w0,t8,o4,um,kwz,y0,q7,q6,f2,q4,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j8⟩|⟨f1,j8⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,j8,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,f1,j8,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o6:=h.q.he.2;have o8:=h.q.hv.2;have o9:=h.q.hc;have t2:=h.q.hi;have t3:=h.q.hr;have t8:=h.cz;have w0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t3;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,h.q.ha,w0,t8,o4,o1,un,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o9,o6,t2,o8,w0,t8,o4,ut,uv,hg,hk,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,h.q.ha,w0,t8,o4,o1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,t2,o8,w0,t8,o4,ut,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,h.q.ha,w0,t8,o4,o1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,t2,o8,w0,t8,o4,ut,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,q9,f5,g3⟩
    ·rcases h.cash67 with q2|⟨q2,q6⟩
     ·linarith only[o9,t2,t3,h.q.hs,w0,t8,o4,re,ut,hk,q5,wax0,wax1,wax2,q0,q2]
     ·rcases h.uCases with q1|⟨q1,q8,f2,f6,f8⟩
      ·linarith only[o9,t3,h.q.hs,w0,t8,o4,re,ue,hk,q5,wax0,wax1,wax2,q0,q2,q1]
      ·linarith only[o9,o6,o8,w0,t8,o4,uk,ur,hk,q5,wax0,wax1,wax2,q0,q6,q1,f2]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exfalso;linarith only[o6,vr,q2]
     ·linarith only[o9,t2,w0,t8,o4,o1,ie,hk,hs,q5,wax0,wax1,wax2,q0,g3,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o6,t2,h.q.ha,w0,t8,o4,o1,un,av,cm,hk,hs,hX,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q2|⟨q2,q6⟩
    ·linarith only[o6,t2,o8,w0,t8,o4,ut,uv,cm,hk,hs,lmu,xmu,q5,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·exfalso;linarith only[q5,q1]
     ·rcases h.vCases with q4|⟨q4,j2,j9,f0,g1,f7⟩
      ·rcases h.cash67 with q3|⟨q3,j3⟩
       ·linarith only[t2,t3,h.q.hs,w0,t8,o4,re,ut,hk,xmu,q5,y,q2,q6,q8,q4,q3]
       ·rcases h.uCases with j4|⟨j4,g7,g8,g9,y1⟩
        ·linarith only[t3,h.q.hs,w0,t8,o4,re,ue,hk,xmu,q5,y,q2,q6,q8,q4,q3,j4]
        ·linarith only[o6,o8,w0,t8,o4,uk,ur,hk,xmu,q5,y,q2,q6,q8,q4,j3,j4,g8]
      ·have vr:=hv q4
       rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·exfalso;linarith only[o6,vr,q3]
       ·linarith only[t2,w0,t8,o4,o1,ie,hk,hs,xmu,q5,y,q2,q6,q8,q4,f7,q3]
     ·linarith only[o6,t2,w0,t8,o4,ut,uv,ue,hk,hs,rv,xmu,y,q2,q6,q1,q8]
     ·linarith only[o6,t2,w0,t8,o4,ut,uv,ue,hk,hs,rv,xmu,y,q2,q6,q1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o3:=h.pay.floor;have o4:=h.pay.pos;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have w0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o7,o8,t4,w0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o7,o8,t4,w0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[o9,t5,o6,o8,t4,w0,t8,o4,o1,un,av,hg,la,high.eq,wax0,wax1,wax2]
   ·linarith only[o9,t1,t5,o6,o8,t4,w0,t8,o4,o1,un,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[o9,o6,o8,t4,w0,t8,o4,o1,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (178) with q0|q0
    ·exfalso;linarith only[o6,o7,o8,t4,w0,h.so,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q2|⟨q2,q6,j6,j0,f9,g2⟩
     ·rcases h.uCases with q1|⟨q1,q8,f2,f6,f8⟩
      ·linarith only[o9,t1,t2,t4,w0,t8,o4,o1,la,high.eq,q5,wax0,wax1,wax2,q0,q2,q1]
      ·linarith only[o9,t1,o6,t2,w0,h.so,t8,o4,um,hg,high.eq,wax0,wax1,wax2,q2,q8,f2]
     ·rcases splitGap53 h.q.hp (by decide) (179) with q1|q1
      ·exfalso;linarith only[o6,hg,high.eq,wax0,q6,j0,q1]
      ·linarith only[o9,t1,t2,w0,t8,o1,o3,ie,high.eq,q5,wax0,wax1,wax2,q2,q6,g2,q1]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9,f5⟩|⟨q0,q7,j1,q9,f5⟩
    ·rcases h.cash67 with q2|⟨q2,q6⟩
     ·exfalso;linarith only[q0,q2]
     ·rcases splitGap53 h.modT (by decide) (174) with q1|q1
      ·rcases h.vCases with q4|⟨q4,j2,j9,f0,g1,f7⟩
       ·linarith only[o9,t5,o8,w0,t8,o3,av,ie,lm,high.eq,q5,wax0,wax1,wax2,q6,q1,q4]
       ·exfalso;linarith only[q0,g1]
      ·linarith only[o9,t5,o6,o7,o8,w0,t8,o3,av,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q1]
    ·rcases step53 p (1653) with q2|q2
     ·linarith only[o9,t5,o7,o8,w0,t8,ut,high.eq,q5,wax0,wax1,wax2,q0,q7,j1,q9,q2]
     ·rcases h.vCases with q1|⟨q1,q8,f2,f6,f8,g0⟩
      ·linarith only[o9,t5,o6,t4,w0,t8,ut,hg,lm,high.eq,wax0,wax1,wax2,q0,j1,q2,q1]
      ·linarith only[o9,t5,o6,o8,w0,t8,o1,high.eq,high.w2,q5,wax0,wax1,wax2,q9,q1,q8,g0]
    ·rcases h.vCases with q2|⟨q2,q6,j6,j0,f9,g2⟩
     ·linarith only[o9,t5,o6,w0,t8,ut,lm,high.eq,high.w5,q5,wax0,wax1,wax2,q0,q7,q9,q2]
     ·exfalso;linarith only[o6,t2,high.w2,j1,q2,q6]
    ·linarith only[o9,t5,o7,o8,w0,t8,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q7,q9]
    ·linarith only[o9,t5,o6,o7,w0,t8,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q7,q9]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9,f5⟩|⟨q0,q7,j1,q9,f5⟩
     ·linarith only[o9,t1,t5,o6,o7,o8,t4,w0,t8,o3,av,lm,high.eq,q5,wax0,y7,q7]
     ·linarith only[o9,t1,t5,o6,o7,o8,w0,t8,ut,high.eq,high.w2,q5,wax0,y7,q0,j1,q9]
     ·linarith only[o9,t1,t5,o6,w0,t8,ut,ie,lm,high.eq,high.w2,high.w5,q5,wax0,y7,q0,q9]
     ·linarith only[o9,t1,t5,o7,o8,w0,t8,ut,ie,lm,high.eq,q5,wax0,y7,q0,q7,q9]
     ·linarith only[o9,t1,t5,o6,o7,w0,t8,ut,ie,lm,high.eq,q5,wax0,y7,q0,q7,q9]
    ·linarith only[o9,t1,t5,o6,o7,o8,w0,t8,o3,ut,av,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q5 with q0|⟨q0,q7⟩|q0
   ·linarith only[t1,t5,o6,o8,t4,w0,t8,o4,o1,un,av,la,high.eq,q5,j7,y,q0]
   ·linarith only[t5,o6,o8,t4,w0,t8,o4,o1,un,av,la,high.eq,q5,j7,y,q0,q7]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0,f9⟩|⟨q2,q6,j6,j0,f9⟩
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·exfalso;linarith only[q2,q1]
     ·linarith only[t1,t5,o6,o7,o8,w0,t8,o3,av,lm,high.eq,high.w2,q5,j7,y,q0,q8]
    ·linarith only[t1,t5,o6,o7,o8,w0,t8,ut,high.eq,high.w2,q5,j7,y,q0,q2,j6,j0]
    ·linarith only[t1,t5,o6,w0,t8,ut,ie,lm,high.eq,high.w2,high.w5,q5,j7,y,q0,q2,j0]
    ·linarith only[t1,t5,o7,o8,w0,t8,ut,ie,lm,high.eq,q5,j7,y,q0,q2,q6,j0]
    ·linarith only[t1,t5,o6,o7,w0,t8,ut,ie,lm,high.eq,q5,j7,y,q0,q2,q6,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q7,j1⟩|q0
   ·linarith only[t1,t5,o6,o8,t4,w0,t8,o4,o1,un,av,la,high.eq,q5,j7,y,q0]
   ·linarith only[o6,w0,t8,o4,o1,un,av,lm,la,high.eq,high.w2,q5,j7,y,q0,q7,j1]
   ·linarith only[t1,t5,o6,o7,o8,w0,t8,o3,ut,av,lm,high.eq,high.w2,q5,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t2,w0,t8,o4,o1,o3,un,av,lm,high.eq,high.w2,q5,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x223
section ProofsLocalPay72PriceProofF12863x117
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
theorem pay72PriceProofF12863x117:Rules53 .f 256 ⟨1000003000,979067899,-939808584,216165589,551470788,-767620377,-65547698,0,142798091,692101826,13957234,45806162,-389906026,100,29000696,9368458,8193462⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o3:=h.pay.floor;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have t9:=h.bi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o9,t2,t9,t8,o4,o1,un,ue,ezr,erz,kz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exfalso;linarith only[o5,o7,h.q.hv.2,w0,w1,az,hz.hw,t0,q0]
   ·rcases h.cash67 with q2|⟨q2,q6⟩
    ·exfalso;linarith only[q0,q2]
    ·linarith only[o9,t1,t5,o5,t2,o7,t3,h.q.ha,t9,t8,o3,ur,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩|⟨q2,q6,j6,j0⟩
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·exfalso;linarith only[q2,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t3,h.q.ha,t9,t8,ur,erz,t0,y0,q0,q8]
    ·linarith only[o9,t1,t5,o6,t2,t9,t8,t7,o1,un,ez,ezr,t0,y0,q0,q6]
    ·linarith only[o9,t1,t5,o5,t2,o7,t9,t8,t7,o1,ut,ezr,erz,t0,y0,j0]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q6,q1]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
      ·exfalso;linarith only[q2,q4]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[o9,t1,t5,o5,t2,t3,t9,t8,t7,ut,erz,hz.hw,t0,y0,q2,q4]
      ·linarith only[o9,t1,t5,t2,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q1,j2]
      ·linarith only[o9,t1,t5,t2,t3,t9,t8,ut,av,erz,t0,y0,q2,j0,q1,q4]
      ·linarith only[o9,t1,t5,t2,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q1,q4]
      ·linarith only[o9,t1,t5,t2,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q1,q4]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
      ·exfalso;linarith only[q2,q4]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[o9,t1,t5,o5,t2,o7,t3,t9,t8,ut,erz,t0,y0,q2,q1,q4]
      ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,ut,ezr,erz,t0,y0,q2,q1,j2]
      ·linarith only[o9,t1,t5,t2,o7,t3,h.q.ha,t9,t8,ut,erz,t0,y0,q2,j0,q4]
      ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,ut,ezr,erz,t0,y0,q2,q1,q4]
      ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,ut,ezr,erz,t0,y0,q2,q1,q4]
    ·linarith only[o9,t1,t5,o7,h.q.ha,t9,t8,re,ut,ue,erz,t0,y0,q2,j6,j0]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t3,t9,t8,t7,ut,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q8]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,ut,ue,erz,t0,y0,q2,j0,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t3,t9,t8,t7,ut,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q8]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,ut,ue,erz,t0,y0,q2,j0,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,ut,ezr,erz,t0,y0,q2,q1]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with q0|⟨q0,q7,j1,q9,f5,g3⟩
   ·rcases h.fix with q2|⟨q2,q6,j6⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·exfalso;linarith only[o7,ez,kwz,tf,q1]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
      ·linarith only[o9,t1,t5,o6,t2,h.q.hK,t9,t8,o4,ut,kwz,y0,q0,q2,q4]
      ·rcases h.zeros60 with ⟨q3,j3⟩|⟨q3,j3⟩|⟨q3,j3,f3,f4⟩|⟨q3,j3,f3,f4⟩|⟨q3,j3,f3,f4⟩|⟨q3,j3,f3,f4⟩|⟨q3,j3,f3,f4⟩
       ·exfalso;linarith only[q2,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
        ·rcases step53 w (0) with j5|j5
         ·linarith only[o9,t1,t5,t2,t9,t8,o4,ut,kwz,y0,q0,q2,q1,q4,j5]
         ·linarith only[o9,t1,t5,h.q.hK,w1,t8,o4,ut,ay,ez,y0,q0,q2,q1,j3,j4,j5]
        ·rcases step53 w (0) with j5|j5
         ·linarith only[o9,t1,t5,t2,t9,t8,o4,ut,kwz,y0,q0,q2,q1,q4,j5]
         ·linarith only[o9,t1,t5,o6,o7,w0,w1,t8,o4,ut,ez,tf,y0,q2,j5]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o3,ut,tf,y0,q0,q2,j3,f3]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,ut,tf,y0,q0,q2,j3,f3,f4]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o3,ut,tf,y0,q0,q2,j3,f3]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,ut,tf,y0,q0,q2,j3,f3,f4]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,ut,tf,y0,q0,q2,j3,f3,f4]
    ·rcases h.uCases with q1|⟨q1,q8,f2,f6,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
      ·exfalso;linarith only[o7,ez,kwz,tf,q4]
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·exfalso;linarith only[q2,q1,q3]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with j4|j4
        ·linarith only[o9,t1,t5,o6,t2,h.q.hK,t9,t8,o4,kwz,y0,q0,q1,q3,j4]
        ·rcases step53 w (0) with j5|j5
         ·linarith only[o9,t1,t5,t2,t9,t8,o4,kwz,y0,q0,q1,q4,q3,j4,j5]
         ·linarith only[o9,t1,t5,o6,o7,w0,w1,t8,o4,ez,tf,y0,q1,q3,j5]
     ·rcases h.cash67 with q4|⟨q4,j2⟩
      ·exfalso;linarith only[q2,q4]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
       ·exfalso;linarith only[o7,ez,kwz,tf,q3]
       ·rcases step53 T (15) with j4|j4
        ·rcases splitGap53 h.modT (by decide) (3) with j5|j5
         ·rcases splitMultiple53 hb0 (by decide) (-2) with g5|g5
          ·linarith only[o9,t1,t5,o6,t2,t9,t8,uk,kwz,y0,q0,q1,f2,j2,j5,g5]
          ·rcases step53 T (10) with g6|g6
           ·linarith only[o9,t1,t5,o6,t2,t9,t8,uk,y0,q0,q1,f2,j2,q3,g5,g6]
           ·linarith only[o9,t1,t5,o6,t2,t9,t8,o4,um,uk,y0,q0,q3,g5,g6]
         ·exfalso;linarith only[q1,j4,j5]
        ·rcases splitGap53 h.modT (by decide) (3) with j5|j5
         ·exfalso;linarith only[um,j4,j5]
         ·linarith only[o9,t1,t5,o6,t2,t9,t8,o4,um,uk,kwz,y0,q0,q3,j5]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q2|⟨q2,q6⟩
    ·linarith only[o9,t1,t5,t2,t9,t8,o4,o1,tf,y0,q0,q9,g3,ve,q2]
    ·linarith only[o9,t1,t5,t2,t9,t8,o4,o1,kz,tf,y0,q0,g3,ve,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o6:=h.q.he.2;have t1:=h.q.hL;have t2:=h.q.hi;have t5:=h.q.hX;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j8⟩|⟨f1,j8⟩
  ·rcases h.fix with q0|⟨q0,q7,j1⟩
   ·rcases hf with q2|q2
    ·rcases more (by omega) with q1|q1
     ·linarith only[t1,t5,o6,t2,w0,w1,t8,o4,o1,un,uv,av,cm,hg,j8,q2,q1]
     ·linarith only[t1,t5,o6,t2,w0,w1,t8,o4,o1,un,uv,cm,hg,f1,j8,q1]
    ·rcases more (by omega) with q1|q1
     ·linarith only[t1,t5,o6,t2,h.q.ha,w0,w1,t8,o4,ut,av,cm,hg,f1,j8,q0,q1]
     ·linarith only[t1,t5,o6,t2,w0,w1,t8,o4,o1,un,uv,cm,hg,f1,j8,q1]
   ·rcases h.cash67 with q2|⟨q2,q6⟩
    ·exfalso;linarith only[q0,q2]
    ·rcases hf with q1|q1
     ·rcases more (by omega) with q4|q4
      ·linarith only[t1,t5,o6,t2,h.q.ha,w0,w1,t8,o4,av,cm,hg,j8,q0,q7,q1,q4]
      ·linarith only[t1,t5,o6,t2,w0,w1,t8,o4,um,cm,hg,f1,j8,q0,q7,q4]
     ·rcases more (by omega) with q4|q4
      ·linarith only[t1,t5,o6,t2,h.q.hv.1,h.q.ha,w0,w1,t8,o4,av,cm,hg,f1,j8,q0,q4]
      ·linarith only[t1,t5,o6,t2,w0,w1,t8,o4,um,cm,hg,f1,j8,q0,q7,q4]
  ·linarith only[t1,t5,t2,w0,w1,t8,o4,ut,uv,cm,hg,ie,gr,her,f1,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t2:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,o7,h.q.ha,h.bi,t8,o4,o1,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o9,o6,t2,o8,w0,w1,t8,o4,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,o7,h.q.ha,h.bi,t8,o4,o1,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,t2,o8,w0,w1,t8,o4,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,o7,h.q.ha,h.bi,t8,o4,o1,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,t2,o8,w0,w1,t8,o4,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[o9,t2,h.q.hs,w0,w1,t8,o4,o1,ur,ue,hk,rv,q5,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o6,t2,o7,w0,w1,t8,o4,o1,re,un,av,cm,hs,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q2|⟨q2,q6⟩
    ·linarith only[o6,t2,o8,w0,w1,t8,o4,ut,uv,cm,hk,lmu,xmu,q5,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·exfalso;linarith only[q5,q1]
     ·linarith only[t2,h.q.hs,w0,w1,t8,o4,o1,ur,ue,hk,rv,xmu,q5,y,q2,q6,q8]
     ·linarith only[t2,h.q.hs,w0,w1,t8,o4,o1,ur,ue,hk,rv,xmu,y,q2,q6,q1,q8]
     ·linarith only[t2,w1,t8,o4,ut,ur,ue,cm,hk,hs,rv,xmu,y,q0,q2,q6,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o3:=h.pay.floor;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o7,o8,t4,w0,w1,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o7,o8,t4,w0,w1,hg,hw,high.eq,wax0]
   ·linarith only[o9,t5,o7,t4,w0,w1,t8,o4,o1,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (114) with q2|q2
     ·exfalso;linarith only[o6,o7,o8,t4,w0,w1,hg,high.eq,wax0,q2]
     ·exfalso;linarith only[o7,t4,w0,w1,hg,ie,high.eq,wax0,q0,q2]
    ·rcases h.vCases with q2|⟨q2,q6,j6,j0,f9,g2⟩
     ·rcases h.uCases with q1|⟨q1,q8,f2,f6,f8⟩
      ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o4,o1,q5,wax0,wax1,q0,q2,q1]
      ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o4,um,hg,high.eq,wax0,wax1,q2,q8,f2]
     ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
      ·exfalso;linarith only[o6,hg,high.eq,wax0,q6,j0,q1]
      ·linarith only[o9,t1,t5,t2,t9,t8,o1,o3,ie,high.eq,q5,wax0,wax1,q2,q6,g2,q1]
   ·linarith only[o9,t2,o7,t4,w0,w1,t8,o4,o1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
    ·rcases step53 i (0) with q2|q2
     ·exfalso;linarith only[o6,o7,t4,w0,hg,la,high.eq,wax0,q0,q2]
     ·rcases step53 r (178) with q1|q1
      ·exfalso;linarith only[o7,o8,t4,w0,w1,hg,high.eq,wax0,q1]
      ·rcases h.uCases with q4|⟨q4,j2,j9,f0,g1⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
        ·rcases step53 k (165) with j4|j4
         ·exfalso;linarith only[o7,o8,w0,w1,wax0,q1,j4]
         ·linarith only[o9,t1,o6,o8,t9,t8,o4,o1,q5,wax0,wax1,wax2,q2,q1,q4,j4]
        ·exfalso;linarith only[o6,o7,o8,w0,w1,ya,hg,high.eq,wax0,q0,q3]
       ·exfalso;linarith only[o6,o7,o8,w0,w1,hg,high.eq,wax0,q0,j9]
    ·rcases h.uCases with q2|⟨q2,q6,j6,j0,f9⟩
     ·rcases h.vCases with q1|⟨q1,q8,f2,f6,f8,g0⟩
      ·rcases h.highCash64 high with ⟨q4,j2⟩|q4|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩
       ·linarith only[o9,t1,o5,t2,w0,w1,t8,o4,q5,wax0,wax1,wax2,q0,q2,q1,q4]
       ·linarith only[o9,t1,o5,t2,t9,t8,o4,o1,high.eq,q5,wax0,wax1,wax2,q0,q2,q1,q4]
       ·linarith only[o9,t1,t2,w0,w1,t8,o4,o1,hg,high.eq,wax0,wax1,wax2,q0,q2,q1,j2]
       ·linarith only[o9,t1,o6,t2,o7,w0,w1,t8,o1,o3,hg,high.eq,wax0,wax1,wax2,q2,j9]
      ·linarith only[o9,t1,t2,t9,t8,o4,o1,ie,high.eq,q5,wax0,wax1,wax2,q0,q2,q1,q8]
     ·linarith only[o9,t1,o6,t2,w0,w1,t8,o4,um,uv,hg,high.eq,wax0,wax1,wax2,q6,j6]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9,f5⟩|⟨q0,q7,j1,q9,f5⟩
    ·rcases h.cash67 with q2|⟨q2,q6⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[o9,t5,t2,t9,t8,o3,uv,av,ie,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
     ·rcases h.vCases with q1|⟨q1,q8,f2,f6,f8,g0⟩
      ·rcases step53 r (170) with q4|q4
       ·exfalso;linarith only[o7,o8,t4,hg,lm,high.eq,q7,q4]
       ·rcases step53 p (834) with q3|q3
        ·linarith only[o9,t5,t9,t8,ut,high.eq,q5,wax0,wax1,wax2,q0,j1,q9,q2,q1,q4,q3]
        ·linarith only[o9,t5,t2,t4,t9,t8,ut,high.eq,wax0,wax1,wax2,q0,j1,q2,q1,q4,q3]
      ·exfalso;linarith only[o6,o8,hg,high.eq,high.w2,q2,q1,q8]
     ·linarith only[o9,t5,t2,t9,t8,ut,ie,high.eq,q5,wax0,wax1,wax2,q0,q7,j1,q9,q2]
    ·rcases h.vCases with q2|⟨q2,q6,j6,j0,f9,g2⟩
     ·rcases step53 k (213) with q1|q1
      ·exfalso;linarith only[o6,lm,high.eq,q5,wax0,q7,q2,q1]
      ·rcases step53 p (834) with q4|q4
       ·linarith only[o9,t5,o6,t2,t9,t8,ut,high.eq,q5,wax0,wax1,wax2,q0,q9,q2,q1,q4]
       ·linarith only[o9,t5,o6,t2,t4,t9,t8,ut,hg,high.eq,wax0,wax1,wax2,q0,q2,q1,q4]
     ·exfalso;linarith only[o6,t2,high.w2,j1,q2,q6]
    ·linarith only[o9,t5,o5,o7,t9,t8,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q7,q9]
    ·linarith only[o9,t5,o5,o7,t9,t8,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q7,q9]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o9,t1,t5,o5,t2,t9,t8,o3,ut,av,ie,lm,high.eq,high.w2,q5,wax0,y7]
    ·linarith only[o9,t1,t5,o5,t2,t9,t8,o3,ut,av,ie,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,t2,w0,w1,t8,o4,o1,un,av,lm,la,high.eq,high.w2,q5,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,t2,w0,w1,t8,o4,o1,un,av,lm,la,high.eq,high.w2,q5,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,t2,w0,w1,t8,o4,o1,un,av,lm,la,high.eq,high.w2,q5,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x117
section ProofsLocalPay72PriceProofF12863x136gen71br11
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
theorem pay72PriceProofF12863x136gen71br11 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨10000003000,9790651988,-9398112841,2211363646,5464840522,-7676203768,-649673666,0,1414141247,120,139567346,10083787296,-3851666190,10,282410783,95249003,81209208⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have t9:=h.bi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o9,t2,h.q.hs,t9,t8,o4,o1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩
   ·linarith only[o9,t1,t5,o5,o7,t3,t9,t8,av,hmin,ez,ezr,erz,t0,y0,q0,q7]
   ·linarith only[o9,t1,t5,o6,t2,t9,t8,t7,o1,ut,rb,hmin,ez,ezr,t0,y0,q7]
   ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,hmin,ezr,erz,t0,y0,q9]
   ·rcases h.zero66 with q2|q2|q2|q2
    ·exfalso;linarith only[q0,q2]
    ·exfalso;linarith only[q7,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o9,t1,t5,o5,t2,t9,t8,t7,o1,ut,hmin,ezr,erz,hz.hw,t0,y0,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t9,t8,t7,o1,un,hmin,ezr,erz,t0,y0,q8]
     ·linarith only[o9,t1,t5,o5,t2,o7,h.q.ha,t9,t8,o1,ut,hmin,erz,t0,y0,q9,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t9,t8,t7,o1,un,hmin,ezr,erz,t0,y0,q1]
     ·linarith only[o9,t1,t5,o5,o7,t9,t8,t7,o1,h.oddLimit,ut,yn,hmin,ezr,erz,t0,y0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o9,t1,t5,t2,o7,t9,t8,o1,un,hmin,ezr,erz,t0,y0,q9,q2,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,hmin,ezr,erz,t0,y0,q2,q8]
     ·linarith only[o9,t1,t5,t2,o7,t3,h.q.ha,t9,t8,o1,ut,hmin,erz,t0,y0,q9,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,hmin,ezr,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,ue,hmin,erz,t0,y0,q2,q1]
   ·linarith only[o9,t1,t5,o7,t9,t8,o1,re,ut,av,ue,hmin,erz,t0,y0,j1,q9]
   ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
    ·exfalso;linarith only[o5,o7,h.q.hv.2,w0,w1,hmin,az,hz.hw,t0,q2]
    ·exfalso;linarith only[q0,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t3,t9,t8,t7,o1,ut,hmin,erz,t0,y0,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,hmin,ezr,erz,t0,y0,q8]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,ue,hmin,erz,t0,y0,q9,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,hmin,ezr,erz,t0,y0,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,ue,hmin,erz,t0,y0,q1]
   ·rcases h.zero67 with q2|q2|q2|⟨q2,q6⟩|q2|q2|q2
    ·exfalso;linarith only[q0,q2]
    ·exfalso;linarith only[q7,q2]
    ·linarith only[o9,t1,t5,o5,t2,o7,t3,t9,t8,t7,o1,ut,hmin,erz,t0,y0,q2]
    ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,hmin,ezr,erz,t0,y0,q6]
    ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,ue,hmin,erz,t0,y0,q9,q2]
    ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,hmin,ezr,erz,t0,y0,q2]
    ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,ue,hmin,erz,t0,y0,q2]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·exfalso;linarith only[o7,ez,kwz,q0]
   ·rcases h.neg hz with q2|⟨q2,q6⟩
    ·rcases h.vCases with q1|⟨q1,q8,f2,f6,f8,g0⟩
     ·rcases h.zeros60 with ⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩|⟨q4,j2,j9,f0⟩
      ·linarith only[o9,t1,t5,o6,t2,t9,t8,o4,av,uk,hmin,tf,y0,q0,q1,q4,j2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·rcases step53 e (0) with j4|j4
        ·linarith only[o9,t1,t5,o7,w0,w1,t8,o4,o1,ut,hmin,tf,y0,q0,q2,j4]
        ·linarith only[o9,t1,t5,t2,t9,t8,o4,o1,ut,ay,hmin,tf,y0,q0,q1,j2,q3,j4]
       ·rcases step53 w (0) with j4|j4
        ·linarith only[o9,t1,t5,o5,t2,t9,t8,o4,o1,ut,hmin,tf,y0,q0,q1,j4]
        ·linarith only[o9,t1,t5,o6,o7,w0,w1,t8,o4,o1,ut,hmin,ez,tf,y0,j4]
      ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,h.pay.floor,ut,hmin,tf,y0,q1,j2,j9]
      ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,ut,hmin,tf,y0,q1,j2,j9,f0]
      ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,h.pay.floor,ut,hmin,tf,y0,q1,j2,j9]
      ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,ut,hmin,tf,y0,q1,j2,j9,f0]
      ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,ut,hmin,tf,y0,q1,j2,j9,f0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[o9,t1,t5,t2,t9,t8,o4,o1,hmin,tf,y0,q2,q1,f6,g0,ve]
    ·rcases h.vCases with q1|⟨q1,q8,f2,f6,f8,g0⟩
     ·linarith only[o9,t1,t5,t2,t9,t8,o4,un,ut,hmin,kwz,tf,y0,q0,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[o9,t1,t5,t2,t9,t8,o4,o1,hmin,tf,y0,q2,q6,q1,g0,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o6:=h.q.he.2;have t1:=h.q.hL;have t2:=h.q.hi;have t5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j8⟩|⟨f1,j8⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q2|q2
    ·linarith only[h.q.hc,t1,t5,o6,t2,h.q.hv.2,h.b0,h.so,h.cz,o4,o1,un,av,hmin,hg,j8,q0,q2]
    ·linarith only[h.q.hc,t1,t5,o6,t2,h.b0,h.so,h.cz,o4,o1,ut,hmin,hg,ie,f1,j8,q2]
   ·rcases more (by omega) with q2|q2
    ·linarith only[h.q.hc,t1,t5,o6,t2,h.q.ha,h.b0,h.so,h.cz,o4,o1,ut,av,hmin,hg,f1,j8,q2]
    ·linarith only[h.q.hc,t1,t5,o6,t2,h.b0,h.so,h.cz,o4,o1,ut,hmin,hg,ie,f1,j8,q2]
  ·linarith only[t1,t5,o6,t2,h.b0,h.so,h.cz,o4,o1,ut,cm,hmin,ie,gr,her,f1,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o6:=h.q.he.2;have o9:=h.q.hc;have t2:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,h.q.ha,w0,w1,t8,o4,o1,ut,av,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
    ·linarith only[o9,o6,t2,w0,w1,t8,o4,o1,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,h.q.ha,w0,w1,t8,o4,o1,ut,av,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,t2,h.q.hv.2,w0,w1,t8,o4,o1,ut,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t2,h.q.ha,w0,w1,t8,o4,o1,ut,av,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
    ·linarith only[o9,o6,t2,w0,w1,t8,o4,o1,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,q9,f5,g3⟩
    ·rcases step53 w (0) with q2|q2
     ·linarith only[o9,t2,h.bi,t8,o4,o1,h.oddLimit,un,ue,yn,hmin,hk,q5,wax0,wax1,wax2,q0,q2]
     ·linarith only[o9,o6,h.q.hv.1,w0,w1,t8,o4,o1,re,ut,hmin,hs,q5,wax0,wax1,wax2,q2]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exfalso;linarith only[o6,vr,q2]
     ·linarith only[o9,o6,t2,w0,w1,t8,o4,o1,hmin,hk,q5,wax0,wax1,wax2,q0,g3,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o6,t2,h.q.ha,w0,w1,t8,o4,o1,re,ut,av,cm,hmin,hs,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q2|⟨q2,q6⟩
    ·linarith only[o6,t2,w0,w1,t8,o4,o1,ut,cm,hmin,ie,hk,lmu,xmu,q5,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·exfalso;linarith only[hmin,q5,q1]
     ·linarith only[o6,t2,w0,w1,t8,o4,o1,ut,ue,hmin,hk,rv,xmu,q5,y,q2,q6,q8]
     ·rcases h.vCases with q4|⟨q4,j2,j9,f0,g1,f7⟩
      ·rcases step53 w (0) with q3|q3
       ·linarith only[t2,h.bi,t8,o4,o1,h.oddLimit,un,ue,yn,cm,hmin,hk,xmu,y,q2,q6,q1,q4,q3]
       ·linarith only[o6,h.q.hv.1,w0,w1,t8,o4,o1,re,ut,cm,hmin,hs,xmu,y,q2,q6,q1,q3]
      ·have vr:=hv q4
       rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·exfalso;linarith only[o6,vr,q3]
       ·linarith only[o6,t2,w0,w1,t8,o4,o1,cm,hmin,hk,xmu,y,q2,q6,q1,q4,f7,q3]
     ·linarith only[o6,t2,w0,w1,t8,o4,o1,ut,ue,cm,hmin,hk,rv,xmu,y,q2,q6,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w0:=h.b0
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
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o7,o8,t4,w0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o7,o8,t4,w0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[o9,t5,o6,o7,t4,w0,t8,o4,o1,ut,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-44) with q0|q0
    ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
     ·rcases h.vCases with q1|⟨q1,q8,f2,f6,f8,g0⟩
      ·linarith only[o9,t1,t5,o6,t2,w0,t8,o4,o1,ut,la,high.eq,q5,wax0,wax1,q0,q2,q1]
      ·rcases splitMultiple53 hgre (by decide) (-46) with q4|q4
       ·linarith only[o9,t1,t5,t2,t9,t8,o4,o1,uv,ie,high.eq,q5,wax0,wax1,q2,q1,q8,q4]
       ·exfalso;linarith only[o6,hmin,hg,high.eq,wax0,q8,f6,q4]
     ·linarith only[o9,t1,t5,o6,t2,t4,w0,t8,o4,o1,ut,av,hg,la,high.eq,wax0,wax1,q2]
    ·linarith only[o9,t1,t5,o6,o7,t4,w0,t8,o4,o1,ut,hmin,hg,la,high.eq,wax0,wax1,q0]
   ·linarith only[o9,o6,t2,t4,w0,t8,o4,o1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hkpe (by decide) (21) with q0|q0
    ·linarith only[o9,t1,o6,o7,t4,w0,h.so,t8,o4,o1,ut,hmin,hg,high.eq,wax0,wax1,wax2,q0]
    ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
     ·linarith only[o9,t1,o6,t2,w0,h.so,t8,o4,o1,un,uv,high.eq,q5,wax0,wax1,wax2,q0,q2]
     ·linarith only[o9,t1,o6,t2,t4,w0,t8,o4,o1,ut,av,hg,la,high.eq,wax0,wax1,wax2,q2]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9,f5⟩|⟨q0,q7,j1,q9,f5⟩
    ·linarith only[o9,t5,o6,o8,t9,t8,uv,av,hmin,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q0,q7]
    ·rcases step53 p (373) with q2|q2
     ·linarith only[o9,t5,o6,o7,t9,t8,o1,ut,hmin,ie,high.eq,q5,wax0,wax1,wax2,q7,q9,q2]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
      ·rcases h.vCases with q4|⟨q4,j2,j9,f0,g1,f7⟩
       ·rcases splitMultiple53 hgre (by decide) (1) with q3|q3
        ·linarith only[o9,t5,t4,t9,t8,o1,ut,hmin,lm,high.eq,q5,wax0,wax1,wax2,j1,q9,q4,q3]
        ·linarith only[o9,t5,o6,t4,t9,t8,o1,ut,high.eq,q5,wax0,wax1,wax2,j1,q2,q1,q4,q3]
       ·linarith only[o9,t5,o6,t2,t9,t8,o1,hmin,high.eq,high.w2,q5,wax0,wax1,wax2,q9,q4,j2,f7]
      ·linarith only[o9,t5,o6,o7,t4,t9,t8,o1,ut,high.eq,high.w2,q5,wax0,wax1,wax2,j1,q9,q1]
    ·rcases h.vCases with q2|⟨q2,q6,j6,j0,f9,g2⟩
     ·rcases step53 r (85) with q1|q1
      ·exfalso;linarith only[o6,t4,hmin,hg,lm,q7,q2,q1]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q4|q4
       ·linarith only[o9,t5,o6,t2,t9,t8,o1,ut,lm,high.eq,q5,wax0,wax1,wax2,q9,q2,q1,q4]
       ·linarith only[o9,t5,o6,t2,t4,t9,t8,o1,ut,lm,high.eq,q5,wax0,wax1,wax2,q9,q2,q4]
     ·exfalso;linarith only[o6,t2,high.w2,j1,q2,q6]
    ·linarith only[o9,t5,o7,o8,t9,t8,o1,ut,hmin,ie,lm,high.eq,q5,wax0,wax1,wax2,q7,q9]
    ·linarith only[o9,t5,o7,o8,t9,t8,o1,ut,hmin,ie,lm,high.eq,q5,wax0,wax1,wax2,q7,q9]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[o9,t1,t5,o6,o7,t4,t9,t8,o1,h.pay.floor,ut,hmin,lm,high.eq,high.w2,q5,wax0,y7]
    ·linarith only[o9,t1,t5,o6,o7,t4,t9,t8,o1,h.pay.floor,ut,hmin,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t2,w0,t8,o4,o1,ut,av,hmin,lm,la,high.eq,high.w2,q5,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t2,w0,t8,o4,o1,ut,av,cm,hmin,lm,la,high.eq,high.w2,q5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t2,w0,t8,o4,o1,ut,av,hmin,lm,la,high.eq,high.w2,q5,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x136gen71br11
section ProofsLocalPay71PriceProofF12863x158p0r5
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x158p0r5
section ProofsLocalPay71PriceProofF12863x100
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
theorem pay71PriceProofF12863x100:Rules53 .f 512 ⟨1000003000,979067899,-939808584,214083219,553553158,-767620377,-65023847,0,141292295,857634504,13957234,1011887032,-389633812,100,28933054,10022723,8127981⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have t9:=h.bi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o9,t2,t9,t8,o4,o1,un,ue,ezr,erz,kz,t0,l0,x0,y0]
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩
   ·linarith only[o9,t1,t5,o5,o7,t3,h.q.ha,t9,t8,ez,ezr,erz,t0,y0,q0,q7]
   ·linarith only[o9,t1,t5,o6,t2,t9,t8,t7,o1,ut,rb,ez,ezr,t0,y0,q7]
   ·linarith only[o9,t1,t5,o5,t2,o7,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q9]
   ·rcases h.zero66 with q2|q2|q2|q2
    ·exfalso;linarith only[q0,q2]
    ·exfalso;linarith only[q7,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o9,t1,t5,o5,t2,t3,t9,t8,t7,o1,ut,erz,hz.hw,t0,y0,q1]
     ·linarith only[o9,t1,t5,t2,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q2,q8]
     ·linarith only[o9,t1,t5,t2,t3,t9,t8,o1,ut,av,erz,t0,y0,q9,q2,q1]
     ·linarith only[o9,t1,t5,t2,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,t2,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q2,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t9,t8,o1,ut,ezr,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,ezr,erz,t0,y0,q2,q8]
     ·linarith only[o9,t1,t5,t2,o7,t3,h.q.ha,t9,t8,o1,ut,erz,t0,y0,q9,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,ezr,erz,t0,y0,q2,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,ezr,erz,t0,y0,q2,q1]
   ·linarith only[o9,t1,t5,o7,t3,t9,t8,o1,re,ut,ue,erz,t0,y0,j1,q9]
   ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
    ·exfalso;linarith only[o5,o7,h.q.hv.2,w0,w1,az,hz.hw,t0,q2]
    ·exfalso;linarith only[q0,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t3,t9,t8,t7,o1,ut,erz,t0,y0,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q8]
     ·linarith only[o9,t1,t5,t2,t3,t9,t8,o1,ut,ue,ezr,erz,t0,y0,q9,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q1]
   ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
    ·exfalso;linarith only[o5,o7,h.q.hv.2,w0,w1,az,hz.hw,t0,q2]
    ·exfalso;linarith only[q0,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o9,t1,t5,o5,t2,o7,t3,t9,t8,t7,o1,ut,erz,t0,y0,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q8]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,o1,ut,ue,erz,t0,y0,q9,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q1]
     ·linarith only[o9,t1,t5,t2,o7,t3,t9,t8,t7,o1,ut,ezr,erz,t0,y0,q1]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
   ·exfalso;linarith only[o7,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
    ·linarith only[o9,t1,t5,o6,t2,t9,t8,o4,o1,ut,ez,kz,kwz,y0,q2]
    ·rcases h.neg hz with q1|⟨q1,q8⟩
     ·rcases h.vCases with q4|⟨q4,j2,j9,f0,g1,f7⟩
      ·rcases h.zeros60 with ⟨q3,j3⟩|⟨q3,j3⟩|⟨q3,j3,f3,f4⟩|⟨q3,j3,f3,f4⟩|⟨q3,j3,f3,f4⟩|⟨q3,j3,f3,f4⟩|⟨q3,j3,f3,f4⟩
       ·linarith only[o9,t1,t5,o6,t2,t9,t8,o4,av,uk,y0,q0,q2,q4,q3,j3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
        ·rcases step53 r (128) with j5|j5
         ·linarith only[o9,t1,t5,t2,h.q.hK,t9,t8,o4,o1,ut,y0,q0,q2,q4,j5]
         ·linarith only[o9,t1,t5,t2,t9,t8,o4,o1,ut,ay,ez,y0,q2,q4,j3,j4,j5]
        ·rcases step53 w (0) with j5|j5
         ·linarith only[o9,t1,t5,o5,t2,t9,t8,o4,o1,ut,y0,q0,q2,q4,j5]
         ·linarith only[o9,t1,t5,o6,o7,w0,w1,t8,o4,o1,ut,ez,tf,y0,j5]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,h.pay.floor,ut,tf,y0,q4,j3,f3]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,ut,tf,y0,q4,j3,f3,f4]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,h.pay.floor,ut,tf,y0,q4,j3,f3]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,ut,tf,y0,q4,j3,f3,f4]
       ·linarith only[o9,t1,t5,o6,t2,w0,w1,t8,o1,ut,tf,y0,q4,j3,f3,f4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[o9,t1,t5,t2,t9,t8,o4,o1,tf,y0,q1,q4,f0,f7,ve]
     ·rcases h.vCases with q4|⟨q4,j2,j9,f0,g1,f7⟩
      ·linarith only[o9,t1,t5,t2,t9,t8,o4,o1,ut,kwz,y0,q0,q2,q1,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[o9,t1,t5,t2,t9,t8,o4,o1,kz,tf,y0,q8,q4,f7,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have t1:=h.q.hL;have t2:=h.q.hi;have t5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,j8⟩|⟨f1,j8⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q2|q2
    ·linarith only[t1,t5,h.q.he.1,t2,h.b0,h.so,h.cz,o4,o1,un,av,cm,hg,ie,j8,q0,q2]
    ·linarith only[t1,t5,t2,h.q.hv.2,h.b0,h.so,h.cz,o4,o1,ut,cm,hg,ie,f1,j8,q2]
   ·rcases more (by omega) with q2|q2
    ·linarith only[t1,t5,h.q.he.1,t2,h.q.ha,h.b0,h.so,h.cz,o4,o1,ut,av,cm,hg,f1,j8,q2]
    ·linarith only[t1,t5,t2,h.q.hv.2,h.b0,h.so,h.cz,o4,o1,ut,cm,hg,ie,f1,j8,q2]
  ·linarith only[t1,t5,t2,h.q.hv.2,h.b0,h.so,h.cz,o4,o1,ut,cm,ie,gr,her,f1,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t2:=h.q.hi;have t8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o9,o5,t2,h.q.ha,h.bi,t8,o4,o1,ut,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o9,t2,o8,h.b0,h.so,t8,o4,o1,ut,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o5,t2,h.q.hv.1,h.q.ha,h.bi,t8,o4,o1,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,t2,o8,h.b0,h.so,t8,o4,o1,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o5,t2,h.q.hv.1,h.q.ha,h.bi,t8,o4,o1,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,t2,o8,h.b0,h.so,t8,o4,o1,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[o9,o5,t2,h.q.hr,h.q.hs,h.bi,t8,o4,o1,ut,hk,rv,q5,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o5,t2,h.q.hs,h.b0,h.so,t8,o4,o1,un,av,cm,hs,rv,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q2|⟨q2,q6⟩
    ·linarith only[t2,o8,h.b0,h.so,t8,o4,o1,ut,cm,ie,hk,lmu,xmu,q5,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·exfalso;linarith only[q5,q1]
     ·linarith only[o5,t2,h.q.hr,h.q.hs,h.bi,t8,o4,o1,ut,hk,rv,xmu,q5,y,q2,q6,q8]
     ·linarith only[o5,t2,h.q.hr,h.q.hs,h.bi,t8,o4,o1,ut,hk,rv,xmu,y,q2,q6,q1,q8]
     ·linarith only[o5,t2,h.q.hs,h.bi,h.so,t8,o4,o1,ut,cm,hk,rv,xmu,y,q0,q2,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o3:=h.pay.floor;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o9:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o7,h.q.hv.2,t4,w0,w1,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o7,h.q.hv.2,t4,w0,w1,hg,hw,high.eq,wax0]
   ·linarith only[o9,t5,o7,t4,w0,w1,t8,o4,o1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o9,t1,t5,o5,t2,o7,t4,w0,w1,t8,o4,o1,av,hg,high.eq,wax0,wax1]
   ·linarith only[o9,o5,t2,o7,t4,w0,w1,t8,o4,o1,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (178) with q2|q2
     ·exfalso;linarith only[o6,o7,h.q.hv.2,t4,w0,w1,hg,high.eq,wax0,q2]
     ·exfalso;linarith only[o7,t4,w0,w1,hg,ie,high.eq,wax0,q0,q2]
    ·rcases h.vCases with q2|⟨q2,q6,j6,j0,f9,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with q1|q1
      ·linarith only[o9,t1,t2,w0,t8,o4,un,ut,la,high.eq,q5,wax0,wax1,wax2,q0,q2,q1]
      ·linarith only[o9,t1,o5,t2,w0,w1,t8,o4,o1,ut,q5,wax0,wax1,wax2,q2,q1]
     ·rcases splitGap53 h.q.hp (by decide) (179) with q1|q1
      ·exfalso;linarith only[o6,hg,high.eq,wax0,q6,j0,q1]
      ·linarith only[o9,t1,t2,t9,t8,o1,o3,ie,high.eq,q5,wax0,wax1,wax2,q2,q6,g2,q1]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9⟩|⟨q0,q7,j1,q9,f5⟩|⟨q0,q7,j1,q9,f5⟩
    ·linarith only[o9,t5,o5,t2,t9,t8,av,ie,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q0,q7]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q2|q2
     ·linarith only[o9,t5,o6,o7,t4,t9,t8,o1,ut,lm,high.w2,q5,wax0,wax1,wax2,q9,q2]
     ·rcases h.vCases with q1|⟨q1,q8,f2,f6,f8,g0⟩
      ·linarith only[o9,t5,o5,t2,t9,t8,o1,ut,high.eq,q5,wax0,wax1,wax2,q7,q9,q2,q1]
      ·linarith only[o9,t5,t2,t9,t8,o1,ie,high.eq,q5,wax0,wax1,wax2,q9,q2,q1,q8,g0]
    ·rcases h.vCases with q2|⟨q2,q6,j6,j0,f9,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
      ·exfalso;linarith only[o6,t4,hg,lm,q7,q2,q1]
      ·linarith only[o9,t5,t2,t9,t8,o1,ut,lm,high.eq,q5,wax0,wax1,wax2,q7,q9,q2,q1]
     ·exfalso;linarith only[o6,t2,high.w2,j1,q2,q6]
    ·linarith only[o9,t5,o5,o7,t9,t8,o1,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q7,q9]
    ·linarith only[o9,t5,o5,o7,t9,t8,o1,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q7,q9]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o9,t1,t5,o5,t2,o7,t9,t8,o1,o3,ut,av,high.eq,high.w2,q5,wax0,y7]
    ·linarith only[o9,t1,t5,o5,t2,o7,t9,t8,o1,o3,ut,av,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o5,t2,w0,w1,t8,o4,o1,un,av,lm,high.eq,high.w2,q5,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o5,t2,w0,w1,t8,o4,o1,un,av,lm,high.eq,high.w2,q5,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o5,t2,w0,w1,t8,o4,o1,un,av,lm,high.eq,high.w2,q5,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x100
section ProofsLocalPay71PriceProofF12863x239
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x239
