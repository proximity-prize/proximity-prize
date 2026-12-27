import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofF6463x81tr1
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
theorem pay72PriceProofF6463x81tr1:Rules53 .f 64 ⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have o9:=h.q.hr;have t2:=h.q.hX;have t4:=h.limit;have t5:=h.cz;have t6:=h.bi;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o6,o8,h.q.hs,t6,t5,o1,y8,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
    ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,o1,ut,erz,az,t0,y0,q0,q3]
    ·exfalso;linarith only[q0,q3]
    ·rcases h.zeros60 with ⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[o6,o7,t2,o3,o8,t6,t5,t4,y8,un,ez,ezr,t0,y0,q3,q8]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·linarith only[o6,o7,t2,o8,o4,t6,t5,y8,un,ezr,erz,hz.hw,t0,y0,j2,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q1]
      ·linarith only[o6,o7,t2,o4,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,j3]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j6,q1]
      ·linarith only[o6,o7,t2,o4,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q1]
     ·rcases h.zero66 with q1|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o2,o8,o9,t6,t5,ut,erz,hz.hw,t0,y0,q0,q2,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5,f0]
        ·linarith only[o6,o7,t2,o2,o9,t6,t5,ut,ezr,erz,t0,y0,q0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,j4,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,f0]
        ·linarith only[o6,o7,t2,o2,o9,t6,t5,ut,ezr,erz,t0,y0,q0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q1,q5]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,av,erz,t0,y0,q0,j2,q1,q2]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,q2,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,f0]
        ·linarith only[o6,o7,t2,o2,o9,t6,t5,ut,ezr,erz,t0,y0,q0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q1,q5]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q2]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,j4]
       ·linarith only[o6,o7,t2,o9,h.q.ha,t6,t5,ut,ezr,erz,t0,y0,q0,j6,j2,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,ue,ezr,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,ezr,erz,t0,y0,q0,j6,q1,q2]
     ·linarith only[o6,o7,t2,o4,o9,t6,t5,re,ut,ez,erz,t0,y0,q0,j6,j2]
     ·rcases h.neg hz with q1|⟨q1,j3⟩
      ·rcases h.vCases with q2|⟨q2,j4,f6,f7,y2,g9⟩
       ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,q5,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,re,ut,erz,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o2,o5,t6,t5,t4,re,ut,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,t6,t5,t4,re,ut,ez,erz,hz.hw,t0,y0,q0,q2,q7]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,ue,erz,t0,y0,q0,q2,f0,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,erz,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q5]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,erz,t0,y0,q0,q1,q2,q5,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,t4,re,ut,erz,t0,y0,q0,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,erz,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
        ·linarith only[o6,o7,t2,o9,t6,t5,t4,ut,ez,erz,hz.hw,t0,y0,q0,q2,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[o6,o7,t2,o8,t6,t5,y8,t0,y0,j2,q1,q2,j4,g9,ve,vr]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o2,o8,o9,t6,t5,t4,y8,un,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,j4]
       ·linarith only[o6,o7,t2,o2,o8,o9,h.q.ha,t6,t5,y8,un,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o2,o8,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,q2]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o4,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q2,j4]
       ·linarith only[o6,o7,t2,o2,t6,t5,y8,un,ez,ezr,erz,hz.hw,t0,y0,j2,q2]
       ·linarith only[o6,o7,t2,o2,o9,t6,t5,t4,ut,ez,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,t6,t5,t4,y8,un,ez,ezr,erz,hz.hw,t0,y0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,j3,q2]
       ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o4,o9,t6,t5,t4,ut,ez,ezr,erz,t0,y0,q0,j4]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q2]
       ·linarith only[o6,o7,t2,o2,o9,t6,t5,t4,ut,ez,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q1]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,ezr,erz,t0,y0,q0,j4]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q2]
       ·linarith only[o6,o7,t2,o4,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q2]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q1]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,h.pay.floor,ur,ezr,erz,az,t0,y0,j0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
    ·exfalso;linarith only[o4,ez,kwz,tf,q3]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
     ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,ut,ez,kz,kwz,y0,q0,q4]
     ·rcases h.neg hz with q1|⟨q1,j3⟩
      ·rcases h.vCases with q2|⟨q2,j4,f6,f7,y2,g9⟩
       ·rcases h.zeros60 with ⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0,f9,g1⟩|⟨q5,f0,f9,g1⟩|⟨q5,f0,f9,g1⟩|⟨q5,f0,f9,g1⟩|⟨q5,f0,f9,g1⟩
        ·exfalso;linarith only[q0,q5]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
         ·linarith only[o6,o7,t2,o8,t7,t8,t5,o1,ut,ay,y0,q0,q3,q4,q2,f0,q7]
         ·rcases step53 w (0) with j9|j9
          ·linarith only[o6,o7,t2,o2,o8,t6,t5,o1,ut,y0,q0,q3,q4,q2,j9]
          ·linarith only[o6,o7,t2,o3,o4,t7,t8,t5,o1,ut,ez,tf,y0,q0,j9]
        ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,ut,tf,y0,q0,q2,f0,f9]
        ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,ut,tf,y0,q0,q2,f0,f9,g1]
        ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,ut,tf,y0,q0,q2,f0,f9]
        ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,ut,tf,y0,q0,q2,f0,f9,g1]
        ·linarith only[o6,o7,t2,o3,t7,t8,t5,ut,ez,tf,y0,q0,q2,f0,f9,g1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[o6,o7,t2,o8,t6,t5,o1,y8,tf,y0,q1,q2,f7,g9,ve]
      ·rcases h.vCases with q2|⟨q2,j4,f6,f7,y2,g9⟩
       ·linarith only[o6,o7,t2,o8,t6,t5,o1,ut,kwz,y0,q0,q3,q4,q1,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[o6,o7,t2,o8,t6,t5,o1,y8,kz,tf,y0,j3,q2,g9,ve]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·rcases h.uCases with q4|⟨q4,q8,j6,j2,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
      ·exfalso;linarith only[o4,ez,kwz,tf,q1]
      ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
       ·exfalso;linarith only[q0,q4,q2]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
        ·linarith only[o6,o7,t2,o3,o8,h.q.hK,t6,t5,o1,kwz,y0,q9,q4,q2,q5]
        ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,y0,q9,q4,q1,q2,q5]
     ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
      ·exfalso;linarith only[o4,ez,kwz,tf,q1]
      ·rcases step53 T (15) with q2|q2
       ·rcases h.neg hz with q5|⟨q5,f0⟩
        ·rcases step53 T (10) with q7|q7
         ·linarith only[o6,o7,t2,o3,o8,t6,t5,uk,tf,y0,q9,j0,q4,j6,q5,q7]
         ·rcases splitGap53 h.modT (by decide) (2) with j9|j9
          ·exfalso;linarith only[um,q7,j9]
          ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,uk,tf,y0,q9,q4,q5,j9]
        ·rcases splitGap53 h.modT (by decide) (3) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j9|j9
          ·linarith only[o6,o7,t2,o3,o8,t6,t5,um,kwz,y0,q9,j0,j6,q5,q7,j9]
          ·linarith only[o6,o7,t2,o8,t6,t5,um,kwz,y0,q9,j0,j6,q1,q5,q7,j9]
         ·exfalso;linarith only[q4,q2,q7]
       ·rcases splitGap53 h.modT (by decide) (3) with q5|q5
        ·exfalso;linarith only[um,q2,q5]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
         ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,um,uk,kwz,y0,q9,q5,q7]
         ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,um,uk,y0,q9,q1,q5,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pos;have o2:=h.q.he.1;have o7:=h.q.hL;have o8:=h.q.hi;have t2:=h.q.hX;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f2,j7⟩|⟨f2,j7⟩
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases hf with q3|q3
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,t2,o2,o8,h.q.ha,t7,t8,t5,o1,ut,cm,hg,ie,j7,q0,q3,q4]
     ·linarith only[o7,t2,o8,t7,t8,t5,o1,ut,uv,cm,hg,ie,f2,j7,q0,q4]
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,t2,o2,o8,h.q.ha,t7,t8,t5,o1,ut,cm,hg,ie,f2,j7,q0,q4]
     ·linarith only[o7,t2,o8,t7,t8,t5,o1,ut,uv,cm,hg,ie,f2,j7,q0,q4]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·rcases hf with q4|q4
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,t2,o2,o8,h.q.ha,t7,t8,t5,o1,av,cm,hg,j7,q0,q9,q4,q1]
      ·linarith only[o7,t2,o2,o8,t7,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,t2,o2,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,av,cm,hg,f2,j7,q0,q1]
      ·linarith only[o7,t2,o2,o8,t7,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
  ·linarith only[o7,t2,o8,t7,t8,t5,o1,um,ut,uv,cm,hg,ie,gr,f2,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o6:=h.q.hc;have o8:=h.q.hi;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o8,t7,t8,t5,o1,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o8,t7,t8,t5,o1,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o8,t7,t8,t5,o1,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[o6,o2,o8,h.q.hr,h.q.hs,h.bi,t5,o1,y8,ue,ie,hk,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o2,o8,h.q.ha,t7,t8,t5,o1,y8,av,ur,cm,ie,hs,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j0⟩
    ·linarith only[o8,t7,t8,t5,o1,um,ut,uv,cm,ie,hk,lmu,xmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
     ·exfalso;linarith only[q6,q4]
     ·linarith only[o2,o8,h.q.hr,h.q.hs,h.bi,t5,o1,y8,ue,ie,hk,xmu,q6,y,q3,j0,q8]
     ·linarith only[o2,o8,h.q.hr,h.q.hs,h.bi,t5,o1,y8,ue,ie,hk,xmu,y,q3,j0,q4,q8]
     ·linarith only[o2,o8,h.q.hs,h.bi,t5,o1,y8,ue,cm,ie,hk,xmu,y,q0,q3,j0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o0:=h.pay.floor;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have t1:=h.q.ha;have t2:=h.q.hX;have t5:=h.cz;have t6:=h.bi;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f3⟩|⟨q6,f3⟩|⟨q6,f3⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·linarith only[o6,t2,o4,t7,t8,t5,o1,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q0|q0
    ·linarith only[o6,o7,t2,o4,t7,t5,o1,y8,un,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.uCases with q3|⟨q3,j0,f1,j8,g3⟩
     ·rcases h.vCases with q4|⟨q4,q8,j6,j2,g6,y1⟩
      ·rcases step53 k (35) with q1|q1
       ·linarith only[o6,o7,t2,o4,t7,t8,t5,o1,y8,ie,q6,wax0,wax1,q0,q3,q1]
       ·linarith only[o6,o7,t2,o2,o8,t6,t5,o1,y8,q6,wax0,wax1,q0,q3,q4,q1]
      ·linarith only[o6,o7,t2,o8,t7,t8,t5,o1,y8,hg,ie,high.eq,wax0,wax1,q3,q4,q8]
     ·linarith only[o6,o7,t2,o2,o8,t7,t8,t5,o1,um,uv,hg,high.eq,wax0,wax1,j0,f1]
   ·linarith only[o6,o2,o8,o4,t7,t5,o1,y8,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q3|q3
     ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,high.eq,wax0,q3]
     ·linarith only[o6,o7,o4,t1,t7,t5,o1,ut,av,hg,la,high.eq,wax0,wax1,wax2,q0,q3]
    ·rcases h.uCases with q3|⟨q3,j0,f1,j8,g3⟩
     ·linarith only[o6,o7,o2,o8,t7,t8,t5,o1,y8,ie,q6,wax0,wax1,wax2,q0,q3]
     ·rcases step53 r (46) with q4|q4
      ·exfalso;linarith only[o4,t7,t8,hg,ie,high.eq,wax0,q0,f1,q4]
      ·linarith only[o6,o7,o2,o8,t7,t8,t5,o1,uv,q6,wax0,wax1,wax2,q3,j0,q4]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
    ·rcases h.cash67 with q3|⟨q3,j0⟩
     ·exfalso;linarith only[q0,q3]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
      ·rcases splitGap53 h.modT (by decide) (23) with q1|q1
       ·rcases step53 r (42) with q2|q2
        ·exfalso;linarith only[o4,o5,t1,hg,ie,lm,q2]
        ·linarith only[o6,t2,t6,t5,o0,av,lm,high.eq,high.w2,q6,wax0,wax1,wax2,j0,q4,q1,q2]
       ·rcases step53 r (42) with q2|q2
        ·exfalso;linarith only[o4,o5,t1,hg,ie,lm,q2]
        ·linarith only[o6,t2,o5,t6,t5,o0,av,lm,high.eq,high.w2,q6,wax0,wax1,wax2,j0,q4,q2]
      ·rcases h.uCases with q1|⟨q1,j3,f4,f5,g7⟩
       ·linarith only[o6,t2,o2,o8,t6,t5,o0,ie,lm,high.eq,q6,wax0,wax1,wax2,j0,q4,q1]
       ·rcases step53 k (53) with q2|q2
        ·linarith only[o6,t2,o4,t6,t5,o0,um,ie,high.eq,high.w5,q6,wax0,wax1,wax2,j0,q4,q2]
        ·linarith only[o6,t2,o2,o8,t6,t5,o0,uv,high.eq,q6,wax0,wax1,wax2,j0,q1,f4,q2]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[o4,o5,t1,hg,lm,high.eq,q9,q4]
      ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
       ·rcases step53 p (158) with q2|q2
        ·exfalso;linarith only[o3,o4,o5,high.eq,q6,wax0,q9,j1,q3,q2]
        ·rcases step53 k (53) with q5|q5
         ·linarith only[o6,t2,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,q3,q4,q1,q2,q5]
         ·linarith only[o6,t2,o8,t1,t6,t5,ut,q6,wax0,wax1,wax2,q0,j1,q3,q4,q1,q5]
       ·exfalso;linarith only[o3,o5,hg,high.eq,high.w2,q3,q1,j3]
     ·rcases h.vCases with q4|⟨q4,q8,j6,j2,g6,y1⟩
      ·rcases h.highCash64 high with ⟨q1,j3⟩|q1|⟨q1,j3,f4,f5⟩|⟨q1,j3,f4,f5⟩
       ·exfalso;linarith only[q0,q1]
       ·linarith only[o6,t2,o2,o8,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q3,q4,q1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
        ·exfalso;linarith only[ay,j3,q2]
        ·rcases step53 p (189) with q5|q5
         ·linarith only[o6,t2,t6,t5,ut,ie,high.eq,q6,wax0,wax1,wax2,q0,q9,q3,q4,f5,q5]
         ·linarith only[o6,t2,o2,o8,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q4,j3,q5]
       ·linarith only[o6,t2,o8,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q3,q4,f4,f5]
      ·linarith only[o6,t2,o8,t6,t5,y8,ie,high.eq,q6,wax0,wax1,wax2,j1,q3,q4,q8,y1]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases step53 k (53) with q4|q4
      ·exfalso;linarith only[o3,lm,high.eq,q6,wax0,q9,q3,q4]
      ·linarith only[o6,t2,o8,t1,t6,t5,ut,hg,high.eq,wax0,wax1,wax2,q0,j5,j1,q3,q4]
     ·exfalso;linarith only[o3,o8,high.w2,j5,q3,j0]
    ·linarith only[o6,t2,o2,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
    ·linarith only[o6,t2,o2,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o6,o7,t2,o2,o4,t6,t5,y8,o0,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o6,o7,t2,o2,o4,t6,t5,y8,o0,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,o4,t7,t8,t5,o1,ut,av,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,o4,t7,t8,t5,o1,ut,av,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,o4,t7,t8,t5,o1,ut,av,la,high.eq,high.w2,q6,f3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF6463x81tr1
section ProofsLocalPay72PriceProofF6463x82tr0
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
theorem pay72PriceProofF6463x82tr0:Rules53 .f 64 ⟨38058492293,35233687096,-39999997000,8652685321,23995937114,-32648622036,-2828480003,0,6129214370,35605387282,722874910,1972170910,-16697440330,10,1170361673,469731276,353560000⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have o9:=h.q.hr;have t2:=h.q.hX;have t4:=h.limit;have t5:=h.cz;have t6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o6,o8,h.q.hs,t6,t5,o1,y8,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
    ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,o1,ut,erz,az,t0,y0,q0,q3]
    ·exfalso;linarith only[q0,q3]
    ·rcases h.zeros60 with ⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[o6,o7,t2,o3,o8,t6,t5,t4,y8,un,ez,ezr,t0,y0,q3,q8]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,j2,q1]
      ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q1]
      ·linarith only[o6,o7,t2,o4,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,j3]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j6,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,t4,y8,un,ezr,erz,t0,y0,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,t4,y8,un,ezr,erz,t0,y0,q1]
     ·rcases h.zero66 with q1|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o2,o8,o9,t6,t5,ut,erz,hz.hw,t0,y0,q0,q2,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5,f0]
        ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,ut,erz,t0,y0,q0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o5,t6,t5,t4,y8,un,ezr,erz,hz.hw,t0,y0,q1,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,j4,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,f0]
        ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,ut,erz,t0,y0,q0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q5]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,av,erz,t0,y0,q0,j2,q1,q2]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,q2,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,f0]
        ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,ut,erz,t0,y0,q0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q5]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q2]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o8,o4,t6,t5,y8,un,ezr,erz,t0,y0,j2,q1,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,j4]
       ·linarith only[o6,o7,t2,o4,o9,h.q.ha,t6,t5,ut,erz,t0,y0,q0,j6,j2,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,ue,ezr,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o4,o9,t6,t5,re,ut,erz,t0,y0,q0,j6,q1,q2]
     ·linarith only[o6,o7,t2,o4,o9,t6,t5,re,ut,ez,erz,t0,y0,q0,j6,j2]
     ·rcases h.neg hz with q1|⟨q1,j3⟩
      ·rcases h.vCases with q2|⟨q2,j4,f6,f7,y2,g9⟩
       ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,q5,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
         ·linarith only[o6,o7,t2,t6,t5,t4,re,ut,ez,erz,hz.hw,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,re,ut,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,ue,erz,t0,y0,q0,q2,f0,q7]
         ·linarith only[o6,o7,t2,t6,t5,t4,re,ut,ez,erz,hz.hw,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,erz,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q5]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,erz,t0,y0,q0,q1,q2,q5,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,erz,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o4,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q7]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[o6,o7,t2,o8,t6,t5,y8,t0,y0,j2,q1,q2,j4,g9,ve,vr]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o2,o8,o9,t6,t5,t4,y8,un,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,j4]
       ·linarith only[o6,o7,t2,o2,o8,o9,h.q.ha,t6,t5,y8,un,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o2,o8,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,q2]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o2,t6,t5,t4,ut,ez,ezr,erz,hz.hw,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,ezr,erz,t0,y0,q0,j4]
       ·linarith only[o6,o7,t2,o2,t6,t5,y8,un,ez,ezr,erz,hz.hw,t0,y0,j2,q2]
       ·linarith only[o6,o7,t2,o2,o9,t6,t5,t4,ut,ez,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,o4,t6,t5,t4,y8,un,ez,ezr,erz,t0,y0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,j3,q2]
       ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o4,o9,t6,t5,t4,ut,ez,ezr,erz,t0,y0,q0,j4]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q2]
       ·linarith only[o6,o7,t2,o2,o9,t6,t5,t4,ut,ez,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q1]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o2,o9,t6,t5,t4,ut,ez,erz,hz.hw,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,ezr,erz,t0,y0,q0,j4]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q2]
       ·linarith only[o6,o7,t2,o4,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q2]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q1]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[o6,o7,t2,o2,o4,o9,h.q.ha,t6,t5,h.pay.floor,av,ur,erz,t0,y0,j0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with q0|⟨q0,q9,j5,j1,f8,g4⟩
   ·rcases h.fix with q3|⟨q3,j0,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exfalso;linarith only[o4,ez,kwz,tf,q4]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
      ·linarith only[o6,o7,t2,o3,o8,h.q.hK,t6,t5,o1,ut,kwz,y0,q0,q3,q1]
      ·rcases h.zeros60 with ⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4,f6,f7⟩|⟨q2,j4,f6,f7⟩|⟨q2,j4,f6,f7⟩|⟨q2,j4,f6,f7⟩|⟨q2,j4,f6,f7⟩
       ·exfalso;linarith only[q3,q2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·rcases step53 r (16) with q7|q7
         ·linarith only[o6,o7,t2,o8,h.q.hK,t6,t5,o1,ut,y0,q0,q3,q4,q1,q7]
         ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,ut,ay,y0,q0,q3,q1,j4,q5,q7]
        ·rcases step53 w (0) with q7|q7
         ·linarith only[o6,o7,t2,o8,h.q.hK,t6,t5,o1,ut,y0,q0,q3,q4,q1,q7]
         ·linarith only[o6,o7,t2,o3,o4,h.b0,h.so,t5,o1,ut,ez,tf,y0,q3,q7]
       ·linarith only[o6,o7,t2,o3,o8,h.b0,h.so,t5,o1,ut,tf,y0,q0,q3,j4,f6]
       ·linarith only[o6,o7,t2,o3,o8,h.b0,h.so,t5,ut,tf,y0,q0,q3,j4,f6,f7]
       ·linarith only[o6,o7,t2,o3,o8,h.b0,h.so,t5,o1,ut,tf,y0,q0,q3,j4,f6]
       ·linarith only[o6,o7,t2,o3,o8,h.b0,h.so,t5,ut,tf,y0,q0,q3,j4,f6,f7]
       ·linarith only[o6,o7,t2,o3,o8,h.b0,h.so,t5,ut,tf,y0,q0,q3,j4,f6,f7]
    ·rcases h.cash67 with q4|⟨q4,q8⟩
     ·exfalso;linarith only[q3,q4]
     ·rcases h.uCases with q1|⟨q1,j3,f4,f5,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
       ·exfalso;linarith only[o4,ez,kwz,tf,q2]
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·exfalso;linarith only[q3,q1,q5]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
         ·linarith only[o6,o7,t2,o3,o8,h.q.hK,t6,t5,o1,kwz,y0,q0,q1,q5,q7]
         ·linarith only[o6,o7,t2,o3,o8,h.b0,h.so,t5,o1,y0,q0,q1,q2,q5,q7]
      ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
       ·exfalso;linarith only[o4,ez,kwz,tf,q2]
       ·rcases step53 T (15) with q5|q5
        ·rcases h.neg hz with q7|⟨q7,g0⟩
         ·rcases step53 T (10) with j9|j9
          ·linarith only[o6,o7,t2,o3,o8,t6,t5,uk,tf,y0,q0,q8,q1,f4,q7,j9]
          ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,uk,tf,y0,q0,q1,q7,j9]
         ·rcases splitGap53 h.modT (by decide) (3) with j9|j9
          ·rcases splitMultiple53 hb0 (by decide) (-2) with g5|g5
           ·linarith only[o6,o7,t2,o3,o8,t6,t5,um,kwz,y0,q0,q8,f4,q7,j9,g5]
           ·linarith only[o6,o7,t2,o8,t6,t5,um,kwz,y0,q0,q8,f4,q2,q7,j9,g5]
          ·exfalso;linarith only[q1,q5,j9]
        ·rcases splitGap53 h.modT (by decide) (3) with q7|q7
         ·exfalso;linarith only[um,q5,q7]
         ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,um,uk,kwz,y0,q0,q2,q7]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q3|⟨q3,j0⟩
    ·linarith only[o6,o7,t2,o8,t6,t5,o1,y8,tf,y0,q0,j1,g4,ve,q3]
    ·linarith only[o6,o7,t2,o8,t6,t5,o1,y8,kz,tf,y0,q0,g4,ve,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o7:=h.q.hL;have o8:=h.q.hi;have t2:=h.q.hX;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f2,j7⟩|⟨f2,j7⟩
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases hf with q3|q3
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,t2,o8,h.q.ha,t7,t8,t5,o1,y8,un,av,cm,hg,ie,j7,q3,q4]
     ·linarith only[o7,t2,o8,t7,t8,t5,o1,y8,un,uv,cm,hg,ie,f2,j7,q4]
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,t2,o8,h.q.ha,t7,t8,t5,o1,ut,av,cm,hg,ie,f2,j7,q0,q4]
     ·linarith only[o7,t2,o8,t7,t8,t5,o1,y8,un,uv,cm,hg,ie,f2,j7,q4]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·rcases hf with q4|q4
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,t2,o2,o8,h.q.ha,t7,t8,t5,o1,av,cm,hg,j7,q0,q9,q4,q1]
      ·linarith only[o7,t2,o2,o8,t7,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,t2,o2,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,av,cm,hg,f2,j7,q0,q1]
      ·linarith only[o7,t2,o2,o8,t7,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
  ·linarith only[o7,t2,o8,t7,t8,t5,o1,ut,uv,cm,hg,ie,gr,her,f2,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o6:=h.q.hc;have o8:=h.q.hi;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o8,t7,t8,t5,o1,y8,un,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o8,t7,t8,t5,o1,y8,un,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o8,t7,t8,t5,o1,y8,un,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[o6,o2,o8,t7,t8,t5,o1,y8,un,ur,hk,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o2,o8,h.q.ha,t7,t8,t5,o1,y8,av,ur,cm,hs,rv,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j0⟩
    ·linarith only[o8,t7,t8,t5,o1,y8,un,uv,cm,ie,hk,lmu,xmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
     ·exfalso;linarith only[q6,q4]
     ·linarith only[o2,o8,t7,t8,t5,o1,y8,un,ur,hk,rv,xmu,q6,y,q3,j0,q8]
     ·linarith only[o2,o8,t7,t8,t5,o1,y8,un,ur,hk,rv,xmu,y,q3,j0,q4,q8]
     ·linarith only[o2,o8,t7,t8,t5,o1,y8,ur,cm,hk,rv,xmu,y,q0,q3,j0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o0:=h.pay.floor;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have t1:=h.q.ha;have t2:=h.q.hX;have t5:=h.cz;have t6:=h.bi;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f3⟩|⟨q6,f3⟩|⟨q6,f3⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·linarith only[o6,t2,o4,t7,t8,t5,o1,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q0|q0
    ·linarith only[o6,o7,t2,o4,t7,t5,o1,y8,un,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases h.uCases with q4|⟨q4,q8,j6,j2,g6⟩
      ·rcases step53 k (35) with q1|q1
       ·linarith only[o6,o7,t2,o4,t7,t8,t5,o1,y8,ie,q6,wax0,wax1,q0,q4,q1]
       ·linarith only[o6,o7,t2,o2,o8,t6,t5,o1,y8,q6,wax0,wax1,q0,q3,q4,q1]
      ·linarith only[o6,o7,t2,o2,o8,t7,t8,t5,o1,um,hg,high.eq,wax0,wax1,q3,q8,j6]
     ·linarith only[o6,o7,t2,o8,t7,t8,t5,o1,y8,hg,ie,high.eq,wax0,wax1,q3,j0,g8]
   ·linarith only[o6,o2,o8,o4,t7,t5,o1,y8,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q3|q3
     ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,high.eq,wax0,q3]
     ·linarith only[o6,o7,o4,t1,t7,t5,o1,ut,av,hg,la,high.eq,wax0,wax1,wax2,q0,q3]
    ·linarith only[o6,o7,o2,o8,t7,t8,t5,o1,ut,av,ie,high.eq,q6,wax0,wax1,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
    ·rcases h.cash67 with q3|⟨q3,j0⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[o6,t2,o2,o8,t6,t5,o0,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,j0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[o4,o5,t1,hg,lm,high.eq,q9,q4]
      ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
       ·rcases step53 p (158) with q2|q2
        ·exfalso;linarith only[o3,o4,o5,high.eq,q6,wax0,q9,j1,q3,q2]
        ·rcases step53 k (53) with q5|q5
         ·linarith only[o6,t2,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,q3,q4,q1,q2,q5]
         ·linarith only[o6,t2,o8,t1,t6,t5,ut,q6,wax0,wax1,wax2,q0,j1,q3,q4,q1,q5]
       ·exfalso;linarith only[o3,o5,hg,high.eq,high.w2,q3,q1,j3]
     ·linarith only[o6,t2,o8,t6,t5,ut,ie,high.eq,q6,wax0,wax1,wax2,q0,q9,j5,j1,q3]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases step53 b (0) with q4|q4
      ·rcases step53 i (0) with q1|q1
       ·rcases step53 k (53) with q2|q2
        ·exfalso;linarith only[lm,high.eq,q6,wax0,q9,q3,q1,q2]
        ·linarith only[o6,t2,o3,o8,t1,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q3,q4,q2]
       ·exfalso;linarith only[o3,q9,q3,q1]
      ·exfalso;linarith only[o3,t6,q9,q3,q4]
     ·exfalso;linarith only[o3,o8,high.w2,j5,q3,j0]
    ·linarith only[o6,t2,o2,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
    ·linarith only[o6,t2,o2,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o6,o7,t2,o5,t1,t6,t5,y8,o0,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o6,o7,t2,o5,t1,t6,t5,y8,o0,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,t7,t8,t5,o1,y8,av,lm,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,t7,t8,t5,o1,y8,av,lm,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,t7,t8,t5,o1,y8,av,lm,la,high.eq,high.w2,q6,f3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF6463x82tr0
section ProofsLocalPay72PriceProofF6463x83tr0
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
theorem pay72PriceProofF6463x83tr0:Rules53 .f 64 ⟨36687183897,35239162672,-39999997000,8714555157,23934309465,-32648864222,-2674897496,0,5736138809,120,722764345,1930189833,-16397433701,10,1168071236,564761115,334362187⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have o9:=h.q.hr;have t2:=h.q.hX;have t4:=h.limit;have t5:=h.cz;have t6:=h.bi;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o6,o8,h.q.hs,t6,t5,o1,y8,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
    ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,o1,ut,erz,az,t0,y0,q0,q3]
    ·exfalso;linarith only[q0,q3]
    ·rcases h.zeros60 with ⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[o6,o7,t2,o3,o8,t6,t5,t4,y8,un,ez,ezr,t0,y0,q3,q8]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·linarith only[o6,o7,t2,o8,o4,t6,t5,y8,un,ezr,erz,hz.hw,t0,y0,j2,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q1]
      ·linarith only[o6,o7,t2,o4,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,j3]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j6,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,t4,y8,un,ezr,erz,t0,y0,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,t4,y8,un,ezr,erz,t0,y0,q1]
     ·rcases h.zero66 with q1|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o2,o8,o9,t6,t5,ut,erz,hz.hw,t0,y0,q0,q2,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5,f0]
        ·linarith only[o6,o7,t2,o2,t6,t5,y8,un,ezr,erz,hz.hw,t0,y0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,j4,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,f0]
        ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,ut,erz,t0,y0,q0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q5]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,av,erz,t0,y0,q0,j2,q1,q2]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·linarith only[o6,o7,t2,o8,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,q2,q5]
        ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,f0]
        ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,ut,erz,t0,y0,q0,j6,j2,q5]
        ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q1,q5]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q5]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q2]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,j4]
       ·linarith only[o6,o7,t2,o4,o9,h.q.ha,t6,t5,re,ut,erz,t0,y0,q0,j2,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,ue,ezr,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o4,o9,t6,t5,re,ut,erz,t0,y0,q0,j6,q1,q2]
     ·linarith only[o6,o7,t2,o4,o9,t6,t5,re,ut,ez,erz,t0,y0,q0,j6,j2]
     ·rcases h.neg hz with q1|⟨q1,j3⟩
      ·rcases h.vCases with q2|⟨q2,j4,f6,f7,y2,g9⟩
       ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
        ·exfalso;linarith only[q0,q5]
        ·exfalso;linarith only[q8,q5]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,q5,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,re,ut,erz,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o2,o5,t6,t5,t4,re,ut,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o4,o9,t6,t5,re,ut,erz,t0,y0,q0,q1,f0,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,erz,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
        ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q5]
        ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
         ·exfalso;linarith only[q0,q7]
         ·exfalso;linarith only[q8,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,re,ut,erz,t0,y0,q0,q1,q2,q5,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,t4,re,ut,erz,t0,y0,q0,q7]
         ·linarith only[o6,o7,t2,o9,t6,t5,t4,re,ut,ez,erz,t0,y0,q0,q2,g0]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q7]
         ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2,q7]
         ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q7]
        ·linarith only[o6,o7,t2,o9,t6,t5,t4,ut,ez,erz,hz.hw,t0,y0,q0,q2,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[o6,o7,t2,o8,t6,t5,y8,t0,y0,j2,q1,q2,j4,g9,ve,vr]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o2,o8,o9,t6,t5,t4,y8,un,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,j4]
       ·linarith only[o6,o7,t2,o2,o8,o9,h.q.ha,t6,t5,y8,un,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o2,o8,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,q2]
       ·linarith only[o6,o7,t2,o8,o9,t6,t5,t4,y8,un,ue,ezr,t0,y0,q1,q2]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q0,q1]
      ·exfalso;linarith only[q8,q1]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o2,o8,o4,o9,t6,t5,ut,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o4,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q2,j4]
       ·linarith only[o6,o7,t2,o2,t6,t5,y8,un,ez,ezr,erz,hz.hw,t0,y0,j2,q2]
       ·linarith only[o6,o7,t2,o2,o9,t6,t5,t4,ut,ez,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,o4,t6,t5,t4,y8,un,ez,ezr,erz,t0,y0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,j3,q2]
       ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o4,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,j4]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q2]
       ·linarith only[o6,o7,t2,o4,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q2]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q1]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[q8,q2]
       ·linarith only[o6,o7,t2,o8,o4,o9,t6,t5,ut,ezr,erz,t0,y0,q0,q1,q2]
       ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,t4,ut,ez,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o4,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,j4]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,ut,erz,t0,y0,q0,j2,q2]
       ·linarith only[o6,o7,t2,o4,o5,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q0,q2]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q2]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q0,q1]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,h.pay.floor,ur,ezr,erz,az,t0,y0,j0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with q0|⟨q0,q9,j5,j1,f8,g4⟩
   ·rcases h.fix with q3|⟨q3,j0,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exfalso;linarith only[o4,ez,kwz,tf,q4]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
      ·linarith only[o6,o7,t2,o3,o8,h.q.hK,t6,t5,o1,ut,kwz,y0,q0,q3,q1]
      ·rcases h.zeros60 with ⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4,f6,f7⟩|⟨q2,j4,f6,f7⟩|⟨q2,j4,f6,f7⟩|⟨q2,j4,f6,f7⟩|⟨q2,j4,f6,f7⟩
       ·exfalso;linarith only[q3,q2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·rcases step53 r (16) with q7|q7
         ·linarith only[o6,o7,t2,o8,h.q.hK,t6,t5,o1,ut,y0,q0,q3,q4,q1,q7]
         ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,ut,ay,y0,q0,q3,q1,j4,q5,q7]
        ·rcases step53 w (0) with q7|q7
         ·linarith only[o6,o7,t2,o8,h.q.hK,t6,t5,o1,ut,y0,q0,q3,q4,q1,q7]
         ·linarith only[o6,o7,t2,o3,o4,t7,t8,t5,o1,ut,ez,tf,y0,q3,q7]
       ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,ut,tf,y0,q0,q3,j4,f6]
       ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,ut,tf,y0,q0,q3,j4,f6,f7]
       ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,ut,tf,y0,q0,q3,j4,f6]
       ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,ut,tf,y0,q0,q3,j4,f6,f7]
       ·linarith only[o6,o7,t2,o3,t7,t8,t5,ut,ez,tf,y0,q0,q3,j4,f6,f7]
    ·rcases h.cash67 with q4|⟨q4,q8⟩
     ·exfalso;linarith only[q3,q4]
     ·rcases h.uCases with q1|⟨q1,j3,f4,f5,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
       ·exfalso;linarith only[o4,ez,kwz,tf,q2]
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·exfalso;linarith only[q3,q1,q5]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
         ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,kwz,y0,q0,q1,q5,q7]
         ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,y0,q0,q1,q2,q5,q7]
      ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
       ·exfalso;linarith only[o4,ez,kwz,tf,q2]
       ·rcases step53 T (15) with q5|q5
        ·rcases h.neg hz with q7|⟨q7,g0⟩
         ·rcases step53 T (10) with j9|j9
          ·linarith only[o6,o7,t2,o3,o8,t6,t5,uk,tf,y0,q0,q8,q1,f4,q7,j9]
          ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,uk,tf,y0,q0,q1,q7,j9]
         ·rcases splitGap53 h.modT (by decide) (3) with j9|j9
          ·rcases splitMultiple53 hb0 (by decide) (-2) with g5|g5
           ·linarith only[o6,o7,t2,o3,o8,t6,t5,um,kwz,y0,q0,q8,f4,q7,j9,g5]
           ·linarith only[o6,o7,t2,o8,t6,t5,um,kwz,y0,q0,q8,f4,q2,q7,j9,g5]
          ·exfalso;linarith only[q1,q5,j9]
        ·rcases splitGap53 h.modT (by decide) (3) with q7|q7
         ·exfalso;linarith only[um,q5,q7]
         ·linarith only[o6,o7,t2,o3,o8,t6,t5,o1,um,uk,kwz,y0,q0,q2,q7]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q3|⟨q3,j0⟩
    ·linarith only[o6,o7,t2,o8,t6,t5,o1,y8,tf,y0,q0,j1,g4,ve,q3]
    ·linarith only[o6,o7,t2,o8,t6,t5,o1,y8,kz,tf,y0,q0,g4,ve,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o7:=h.q.hL;have o8:=h.q.hi;have t2:=h.q.hX;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f2,j7⟩|⟨f2,j7⟩
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases hf with q3|q3
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,t2,o3,o8,t7,t8,t5,o1,y8,un,uv,av,cm,hg,j7,q3,q4]
     ·linarith only[o7,t2,o3,o8,t7,t8,t5,o1,y8,un,uv,cm,hg,f2,j7,q4]
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,t2,o3,o8,h.q.ha,t7,t8,t5,o1,ut,av,cm,hg,f2,j7,q0,q4]
     ·linarith only[o7,t2,o3,o8,t7,t8,t5,o1,y8,un,uv,cm,hg,f2,j7,q4]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·rcases hf with q4|q4
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,t2,o3,o8,h.q.ha,t7,t8,t5,o1,av,cm,hg,j7,q0,q9,q4,q1]
      ·linarith only[o7,t2,o3,o8,t7,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,t2,o3,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,av,cm,hg,f2,j7,q0,q1]
      ·linarith only[o7,t2,o3,o8,t7,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
  ·linarith only[o7,t2,o3,o8,t7,t8,t5,o1,y8,un,uv,cm,gr,her,f2,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o6:=h.q.hc;have o8:=h.q.hi;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o3,o8,t7,t8,t5,o1,y8,un,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o8,t7,t8,t5,o1,y8,un,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o8,t7,t8,t5,o1,y8,un,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j5,j1,f8,g4⟩
    ·rcases step53 w (0) with q3|q3
     ·linarith only[o6,o8,h.bi,t8,t5,o1,y8,un,ue,hk,q6,wax0,wax1,wax2,q0,q3]
     ·rcases h.uCases with q4|⟨q4,q8,j6,j2,g6⟩
      ·linarith only[o6,o3,o4,t7,t8,t5,o1,y8,re,hs,q6,wax0,wax1,wax2,q3,q4]
      ·linarith only[o6,o3,o8,h.bi,t5,o1,uk,ur,hk,q6,wax0,wax1,wax2,q0,q4,q8]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exfalso;linarith only[o3,vr,q3]
     ·linarith only[o6,o3,o8,t7,t8,t5,o1,y8,hk,q6,wax0,wax1,wax2,q0,g4,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o3,o8,h.q.ha,t7,t8,t5,o1,y8,un,av,ue,cm,hs,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j0⟩
    ·linarith only[o3,o8,t7,t8,t5,o1,y8,un,uv,cm,hk,lmu,xmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
     ·exfalso;linarith only[q6,q4]
     ·linarith only[o3,o8,t7,t8,t5,o1,ut,uv,ue,hk,rv,xmu,q6,y,q3,j0,q8]
     ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
      ·rcases step53 w (0) with q2|q2
       ·linarith only[o8,h.bi,t8,t5,o1,y8,un,ue,hk,xmu,y,q3,j0,q4,q8,q1,q2]
       ·rcases h.uCases with q5|⟨q5,f0,f9,g1,y6⟩
        ·linarith only[o3,o4,t7,t8,t5,o1,y8,re,hs,xmu,y,q3,j0,q4,q8,q2,q5]
        ·linarith only[o3,o8,h.bi,t5,o1,uk,ur,hk,xmu,y,q3,j0,q4,q8,q1,q5,f0]
      ·have vr:=hv q1
       rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
       ·exfalso;linarith only[o3,vr,q2]
       ·linarith only[o3,o8,t7,t8,t5,o1,y8,hk,xmu,y,q3,j0,q4,q8,q1,g2,q2]
     ·linarith only[o3,o8,t7,t8,t5,o1,ut,uv,ue,cm,hk,rv,xmu,y,q3,j0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o0:=h.pay.floor;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have t1:=h.q.ha;have t2:=h.q.hX;have t5:=h.cz;have t6:=h.bi;have t7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f3⟩|⟨q6,f3⟩|⟨q6,f3⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o4,o5,t1,t7,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o4,o5,t1,t7,h.so,hg,hw,high.eq,wax0]
   ·linarith only[o6,t2,o3,o4,t7,t5,o1,y8,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (28) with q0|q0
    ·linarith only[o6,o7,t2,o3,o4,t7,h.so,t5,o1,y8,av,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[o6,o7,t2,o3,o8,t7,h.so,t5,o1,ut,av,hg,la,high.eq,wax0,wax1,q0]
   ·linarith only[o6,o3,o8,o4,t7,t5,o1,y8,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[o6,o7,o3,o8,o4,t7,t5,o1,y8,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
    ·rcases h.cash67 with q3|⟨q3,j0⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[o6,t2,o3,o8,t6,t5,o0,uv,av,lm,high.eq,high.w2,q6,wax0,wax1,wax2,j0]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exfalso;linarith only[o3,o4,o5,t1,hg,lm,q3]
     ·rcases h.vCases with q4|⟨q4,q8,j6,j2,g6,y1⟩
      ·rcases step53 a (0) with q1|q1
       ·rcases step53 k (53) with q2|q2
        ·rcases step53 r (42) with q5|q5
         ·exfalso;linarith only[t1,hg,high.eq,q9,q3,q5]
         ·exfalso;linarith only[high.eq,q6,wax0,q1,q2,q5]
        ·linarith only[o6,t2,o3,o8,t1,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q4,q2]
       ·rcases step53 p (158) with q2|q2
        ·linarith only[o6,t2,o3,o4,o5,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,j1,q2]
        ·rcases step53 k (53) with q5|q5
         ·linarith only[o6,t2,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,j5,q4,q1,q2,q5]
         ·linarith only[o6,t2,o3,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,j1,q4,q1,q5]
      ·linarith only[o6,t2,o3,o8,t6,t5,y8,high.eq,high.w2,q6,wax0,wax1,wax2,j1,q4,q8,y1]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases step53 b (0) with q4|q4
      ·rcases step53 i (0) with q1|q1
       ·rcases step53 k (53) with q2|q2
        ·exfalso;linarith only[lm,high.eq,q6,wax0,q9,q3,q1,q2]
        ·linarith only[o6,t2,o3,o8,t1,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q3,q4,q2]
       ·exfalso;linarith only[o3,q9,q3,q1]
      ·exfalso;linarith only[o3,t6,q9,q3,q4]
     ·exfalso;linarith only[o3,o8,high.w2,j5,q3,j0]
    ·linarith only[o6,t2,o3,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
    ·linarith only[o6,t2,o3,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o6,o7,t2,o3,t1,t6,t5,y8,o0,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o6,o7,t2,o3,t1,t6,t5,y8,o0,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o3,o8,t7,t5,o1,y8,ut,av,lm,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o3,o8,t7,t5,o1,y8,ut,av,lm,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o3,o8,t7,t5,o1,y8,ut,av,lm,la,high.eq,high.w2,q6,f3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF6463x83tr0
section ProofsLocalPay71PriceProofF6463x69p2r0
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
theorem pay71PriceProofF6463x69p2r0:Rules53 .f 64 ⟨20000000100,20000000100,861288520,1251759459,10556636002,-11808395062,-1333919753,0,1099259259,20000000120,630123462,3642663523,-6012762146,10,389151235,684537037,80084877⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o0:=h.pay.floor;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have o9:=h.q.hr;have t2:=h.q.hX;have t4:=h.limit;have t5:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o6,o8,o4,h.q.hK,t5,o1,y8,ue,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[o6,o7,t2,o4,o5,t5,o1,um,ut,ez,az,hz.hw,t0,y0,q0]
   ·linarith only[o6,o7,t2,o4,o5,t5,o0,un,ez,ezr,az,hz.hw,t0,y0,q9]
   ·rcases h.zeros60 with ⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩
    ·linarith only[o6,o7,t2,o2,o4,o5,t5,um,ezr,erz,az,t0,y0,q0,j0]
    ·linarith only[o6,o7,t2,o4,o5,o9,t5,t4,ut,ez,t0,y0,q0,q3,j0]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,q8⟩|q4|q4|q4
     ·exfalso;linarith only[q3,q4]
     ·exfalso;linarith only[j0,q4]
     ·linarith only[o6,o7,t2,o2,o4,o9,t5,ut,erz,t0,y0,q3,f1,j8,q4]
     ·rcases step53 a (23) with q1|q1
      ·rcases step53 r (10) with q2|q2
       ·linarith only[o6,o7,t2,o2,o5,t5,t4,ut,erz,hz.hw,t0,y0,q3,q4,q2]
       ·rcases splitGap53 h.q.hp (by decide) (5) with q5|q5
        ·linarith only[o6,o7,t2,o4,t5,ut,ez,erz,t0,y0,q3,q4,q1,q2,q5]
        ·linarith only[o6,o7,t2,o2,o5,t5,o0,ut,az,t0,y0,q3,q4,q1,q5]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·exfalso;linarith only[o3,o4,t4,ez,q1,q2]
       ·linarith only[o6,o7,t2,o2,o4,t5,o0,ut,ez,hz.hw,t0,y0,q3,q1,q2]
     ·linarith only[o6,o7,t2,o2,o4,o9,t5,t4,ut,ez,hz.hw,t0,y0,q3,q8]
     ·linarith only[o6,o7,t2,o2,o4,t5,ut,ez,az,hz.hw,t0,y0,q3,f1,q4]
     ·linarith only[o6,o7,t2,o2,o4,t5,t4,re,ut,ez,hz.hw,t0,y0,q3,q4]
     ·linarith only[o6,o7,t2,o2,o4,t5,t4,re,ut,ez,hz.hw,t0,y0,q3,q4]
    ·linarith only[o6,o7,t2,o4,t5,t4,re,ut,ue,ez,t0,y0,q0,q3,j8]
    ·linarith only[o6,o7,t2,o4,o5,t5,ut,ez,erz,az,t0,y0,q3,f1,j8]
    ·rcases h.neg hz with q4|⟨q4,q8⟩
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[j0,q1]
      ·linarith only[o6,o7,t2,o4,o5,t5,t4,ut,ez,erz,t0,y0,q3,j8,q1]
      ·linarith only[o6,o7,t2,o4,o9,t5,t4,ut,ez,erz,t0,y0,q3,q1,j3]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t5,ut,erz,t0,y0,q3,j8,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,o9,t5,t4,ut,erz,t0,y0,q3,q1]
      ·linarith only[o6,o7,t2,o4,o5,o9,t5,t4,ut,ez,hz.hw,t0,y0,q3,q1]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[j0,q1]
      ·linarith only[o6,o7,t2,o2,o8,o9,t5,t4,y8,ut,ezr,t0,y0,q4,q1]
      ·linarith only[o6,o7,t2,o8,o4,o9,t5,t4,y8,ut,ue,t0,y0,q4,j3]
      ·linarith only[o6,o7,t2,o2,o8,o4,o9,h.q.ha,t5,ut,t0,y0,q3,q4,q1]
      ·linarith only[o6,o7,t2,o8,o4,o9,t5,t4,ut,ue,t0,y0,q3,q4,q1]
      ·linarith only[o6,o7,t2,o8,o4,o9,t5,t4,ut,ue,t0,y0,q3,q4,q1]
    ·linarith only[o6,o7,t2,o4,o9,t5,t4,re,ut,ez,t0,y0,q0,q3,j8]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exfalso;linarith only[o4,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
    ·linarith only[o6,o7,t2,o3,o8,o4,t5,o1,y8,ut,uk,kwz,y0,q3]
    ·rcases h.uCases with q4|⟨q4,q8,j6,j2,g6⟩
     ·rcases h.zeros60 with ⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3,f4,f5⟩|⟨q1,j3,f4,f5⟩|⟨q1,j3,f4,f5⟩|⟨q1,j3,f4,f5⟩|⟨q1,j3,f4,f5⟩
      ·linarith only[o6,o7,t2,o3,o8,o4,h.b0,h.so,t5,o1,y0,q0,q3,q4,q1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·rcases step53 r (16) with q5|q5
        ·linarith only[o6,o7,t2,o8,o4,h.q.hK,t5,o1,y8,y0,q0,q3,q4,q5]
        ·linarith only[o6,o7,t2,o3,o8,o4,t5,o1,y8,ay,y0,q3,q4,j3,q2,q5]
       ·rcases step53 w (0) with q5|q5
        ·linarith only[o6,o7,t2,o8,o4,h.q.hK,t5,o1,y8,y0,q0,q3,q4,q5]
        ·linarith only[o6,o7,t2,o3,o8,o4,h.b0,h.so,t5,o1,y8,tf,y0,q4,q5]
      ·linarith only[o6,o7,t2,o3,o8,o4,h.b0,h.so,t5,o1,y8,tf,y0,q4,j3,f4]
      ·linarith only[o6,o7,t2,o3,o8,o4,h.b0,h.so,t5,y8,tf,y0,q4,j3,f4,f5]
      ·linarith only[o6,o7,t2,o3,o8,o4,h.b0,h.so,t5,o1,y8,tf,y0,q4,j3,f4]
      ·linarith only[o6,o7,t2,o3,o4,h.b0,h.so,t5,y8,ez,tf,y0,q4,j3,f4,f5]
      ·linarith only[o6,o7,t2,o3,o4,h.b0,h.so,t5,y8,ez,tf,y0,q4,j3,f4,f5]
     ·rcases h.fix with q1|⟨q1,j3,f4⟩
      ·exfalso;linarith only[q8,q1]
      ·linarith only[o6,o7,t2,o3,o8,o4,t5,o1,uk,tf,y0,q0,q4,j6,f4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f2,j7⟩|⟨f2,j7⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,uk,cm,hg,ie,j7,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,f2,j7,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,gr,hw,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o4:=h.q.hv.1;have o6:=h.q.hc;have o8:=h.q.hi;have o9:=h.q.hr;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o9;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,o4,h.q.ha,t7,t8,t5,o1,ut,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o2,o8,o4,t7,t8,t5,o1,um,ut,hg,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,o4,h.q.ha,t7,t8,t5,o1,ut,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o2,o8,o4,t7,t8,t5,o1,um,ut,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,o4,h.q.ha,t7,t8,t5,o1,ut,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o2,o8,o4,t7,t8,t5,o1,um,ut,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[o6,o2,o8,o4,o9,h.q.hK,t5,o1,y8,ur,hs,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o2,o8,o4,h.q.ha,t7,t8,t5,o1,ut,av,uk,cm,hs,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j0⟩
    ·linarith only[o2,o8,o4,t7,t8,t5,o1,um,ut,cm,hs,lmu,xmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
     ·exfalso;linarith only[q6,q4]
     ·linarith only[o2,o8,o4,o9,h.q.hK,t5,o1,y8,ur,hs,xmu,q6,y,q3,j0,q8]
     ·linarith only[o2,o8,o4,o9,h.q.hK,t5,o1,y8,ur,hs,xmu,y,q3,j0,q4,q8]
     ·linarith only[o2,o8,o4,o9,h.q.hs,t5,o1,y8,ur,cm,hs,xmu,y,q0,q3,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have t1:=h.q.ha;have t2:=h.q.hX;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f3⟩|⟨q6,f3⟩|⟨q6,f3⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·linarith only[o6,t2,o4,t7,t8,t5,o1,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q0|q0
    ·linarith only[o6,o7,t2,o4,t1,t7,t5,o1,ut,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.uCases with q3|⟨q3,j0,f1,j8,g3⟩
     ·rcases step53 k (35) with q4|q4
      ·linarith only[o6,o7,t2,o4,t7,t8,t5,o1,y8,ie,q6,wax0,wax1,q0,q3,q4]
      ·linarith only[o6,o7,t2,o2,o8,o4,t5,o1,y8,q6,wax0,wax1,q0,q3,q4]
     ·linarith only[o6,o7,t2,o2,o8,o4,t7,t8,t5,o1,um,hg,high.eq,wax0,wax1,j0,f1]
   ·linarith only[o6,o2,o8,o4,t1,t7,t5,o1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q3|q3
     ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,high.eq,wax0,q3]
     ·linarith only[o6,o7,o8,o4,t7,t5,o1,ut,av,la,high.eq,q6,wax0,wax1,wax2,q0,q3]
    ·rcases h.uCases with q3|⟨q3,j0,f1,j8,g3⟩
     ·linarith only[o6,o7,o2,o8,o4,t7,t8,t5,o1,y8,q6,wax0,wax1,wax2,q0,q3]
     ·linarith only[o6,o7,o2,o8,o4,t7,t8,t5,o1,um,hg,high.eq,wax0,wax1,wax2,j0,f1]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
    ·rcases h.cash67 with q3|⟨q3,j0⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[o6,t2,o2,o8,o4,t5,av,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q9,j0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[o4,o5,t1,hg,lm,high.eq,q9,q4]
      ·rcases step53 p (158) with q1|q1
       ·exfalso;linarith only[o3,o4,o5,high.eq,q6,wax0,q9,j1,q3,q1]
       ·rcases step53 k (53) with q2|q2
        ·linarith only[o6,t2,o4,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,q3,q4,q1,q2]
        ·linarith only[o6,t2,o8,o4,t1,t5,ut,q6,wax0,wax1,wax2,q0,j1,q3,q4,q2]
     ·rcases h.highCash64 high with ⟨q4,q8⟩|q4|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[o6,t2,o2,o8,o4,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q3,q4]
      ·linarith only[o6,t2,o8,o4,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q3,q8,j2]
      ·linarith only[o6,t2,o8,t5,ut,ie,high.eq,q6,wax0,wax1,wax2,q0,q9,j5,q3,j2]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases h.highCash64 high with ⟨q4,q8⟩|q4|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩
      ·exfalso;linarith only[q0,q4]
      ·rcases step53 i (0) with q1|q1
       ·rcases step53 k (53) with q2|q2
        ·exfalso;linarith only[lm,high.eq,q6,wax0,q9,q3,q1,q2]
        ·linarith only[o6,t2,o3,o8,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q3,q4,q2]
       ·exfalso;linarith only[o3,q9,q3,q1]
      ·linarith only[o6,t2,o8,o4,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q8,j6,j2]
      ·rcases step53 i (0) with q1|q1
       ·rcases step53 r (44) with q2|q2
        ·rcases step53 a (2) with q5|q5
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
          ·exfalso;linarith only[ay,q8,q7]
          ·rcases splitGap53 h.q.hp (by decide) (21) with j9|j9
           ·exfalso;linarith only[o3,hg,lm,q8,q1,j9]
           ·exfalso;linarith only[o8,q9,q3,q2,j9]
         ·exfalso;linarith only[hg,lm,q9,q3,q1,q2,q5]
        ·rcases step53 p (154) with q5|q5
         ·rcases step53 a (4) with q7|q7
          ·exfalso;linarith only[o3,high.eq,q6,wax0,q3,j2,q1,q2,q5,q7]
          ·rcases splitGap53 h.q.hp (by decide) (22) with j9|j9
           ·exfalso;linarith only[o3,hg,high.eq,high.w5,q1,q7,j9]
           ·rcases step53 r (46) with g5|g5
            ·exfalso;linarith only[o8,q9,q3,j9,g5]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with y4|y4
             ·exfalso;linarith only[ay,high.eq,q6,wax0,q3,j2,q1,q5,j9,g5,y4]
             ·rcases step53 e (0) with y3|y3
              ·exfalso;linarith only[o8,q9,q3,y3]
              ·rcases step53 k (54) with y5|y5
               ·exfalso;linarith only[ya,high.eq,high.w5,q6,wax0,q1,y4,y3,y5]
               ·linarith only[o6,t2,o8,t5,ut,high.eq,high.w5,q6,wax0,wax1,wax2,q0,q3,j2,y3,y5]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
          ·linarith only[o6,t2,o3,o8,t5,ut,ay,high.eq,q6,wax0,wax1,wax2,q0,q3,j2,q2,q7]
          ·rcases step53 e (0) with j9|j9
           ·exfalso;linarith only[o8,q9,q3,j9]
           ·rcases step53 k (53) with g5|g5
            ·exfalso;linarith only[high.w5,q6,wax0,q1,q2,j9,g5]
            ·linarith only[o6,t2,o3,o8,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q3,j2,q5,g5]
       ·exfalso;linarith only[o3,q9,q3,q1]
     ·exfalso;linarith only[o3,o8,high.w2,j5,q3,j0]
    ·linarith only[o6,t2,o2,o4,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
    ·linarith only[o6,t2,o2,o4,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
     ·linarith only[o6,o7,t2,o2,o4,t5,h.pay.floor,av,ie,lm,high.eq,high.w2,q6,wax0,y7,q9]
     ·linarith only[o6,o7,t2,o2,o8,o4,t5,ut,high.eq,high.w2,q6,wax0,y7,q0,q9,j1]
     ·linarith only[o6,o7,t2,o3,t5,ut,ie,lm,high.eq,high.w2,high.w5,q6,wax0,y7,q0,j1]
     ·linarith only[o6,o7,t2,o2,o4,t5,ut,ie,lm,high.eq,q6,wax0,y7,q0,q9,j1]
     ·linarith only[o6,o7,t2,o2,o4,t5,ut,ie,lm,high.eq,q6,wax0,y7,q0,q9,j1]
    ·linarith only[o6,o7,t2,o2,o4,t5,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,o4,t1,t7,t8,t5,o1,ut,av,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,o4,t1,t7,t5,o1,ut,av,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,o4,t1,t7,t8,t5,o1,ut,av,lm,high.w2,q6,f3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x69p2r0
section ProofsLocalPay72PriceProofF6463x73tr10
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
theorem pay72PriceProofF6463x73tr10:Rules53 .f 64 ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have o9:=h.q.hr;have t4:=h.limit;have t5:=h.cz;have t6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o6,o8,h.q.hs,t6,t5,o1,un,ut,ue,ezr,erz,t0,l0,y0]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[o6,o7,o4,h.q.hv.2,t6,t5,o1,um,ut,ez,az,hz.hw,t0,y0,q0]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[o6,o7,o2,o8,o4,o9,t6,t5,av,ur,erz,t0,y0,q9,j0]
   ·rcases h.zeros60 with ⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩
    ·rcases h.cash67 with q4|⟨q4,q8⟩
     ·exfalso;linarith only[q3,q4]
     ·linarith only[o6,o7,o2,o8,o4,o9,t6,t5,av,ur,erz,t0,y0,j0,q8]
    ·linarith only[o6,o7,o3,o8,t6,t5,t4,y8,un,ez,ezr,t0,y0,q0,j0]
    ·linarith only[o6,o7,o8,o4,t6,t5,t4,y8,ut,ezr,erz,hz.hw,t0,y0,j8]
    ·rcases h.zero66 with q4|q4|q4|q4
     ·exfalso;linarith only[q3,q4]
     ·exfalso;linarith only[j0,q4]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[j0,q1]
      ·linarith only[o6,o7,o2,o8,o9,t6,t5,t4,ut,erz,hz.hw,t0,y0,q3,q1]
      ·linarith only[o6,o7,o8,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q3,q4,j3]
      ·linarith only[o6,o7,o8,o9,t6,t5,ut,av,erz,t0,y0,q3,j8,q4,q1]
      ·linarith only[o6,o7,o8,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q3,q4,q1]
      ·linarith only[o6,o7,o8,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q3,q4,q1]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[j0,q1]
      ·linarith only[o6,o7,o8,o4,t6,t5,y8,un,ezr,erz,t0,y0,j8,q4,q1]
      ·linarith only[o6,o7,o2,o8,o4,t6,t5,y8,un,ezr,erz,t0,y0,q4,j3]
      ·linarith only[o6,o7,o8,o4,t6,t5,y8,un,ezr,erz,hz.hw,t0,y0,j8,q1]
      ·linarith only[o6,o7,o8,o4,t6,t5,y8,un,ezr,erz,hz.hw,t0,y0,q4,q1]
      ·linarith only[o6,o7,o8,o4,t6,t5,y8,un,ezr,erz,hz.hw,t0,y0,q4,q1]
    ·linarith only[o6,o7,o8,o4,h.q.ha,t6,t5,re,ut,erz,t0,y0,q3,f1,j8]
    ·rcases h.neg hz with q4|⟨q4,q8⟩
     ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q3,q2]
       ·exfalso;linarith only[j0,q2]
       ·linarith only[o6,o7,o2,o8,o4,o9,t6,t5,t4,ut,erz,t0,y0,q3,q2]
       ·linarith only[o6,o7,o9,t6,t5,t4,re,ut,ue,erz,t0,y0,q3,q1,j4]
       ·linarith only[o6,o7,o9,t6,t5,ut,ue,erz,hz.hw,t0,y0,q3,j8,q1,q2]
       ·linarith only[o6,o7,o9,t6,t5,t4,re,ut,ue,erz,t0,y0,q3,q1,q2]
       ·linarith only[o6,o7,o9,t6,t5,t4,re,ut,ue,erz,t0,y0,q3,q1,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
       linarith only[o6,o7,o8,t6,t5,y8,t0,y0,j8,q4,q1,j3,g2,ve,vr]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[j0,q1]
      ·linarith only[o6,o7,o2,o8,o9,t6,t5,t4,y8,un,ezr,t0,y0,q4,q1]
      ·linarith only[o6,o7,o8,o4,o9,t6,t5,t4,y8,un,ezr,t0,y0,q4,j3]
      ·linarith only[o6,o7,o2,o8,o9,t6,t5,y8,un,av,ezr,t0,y0,q4,q1]
      ·linarith only[o6,o7,o8,o9,t6,t5,t4,y8,un,ue,ezr,t0,y0,q4,q1]
      ·linarith only[o6,o7,o8,o9,t6,t5,t4,y8,un,ue,ezr,t0,y0,q4,q1]
    ·rcases h.zero67 with q4|q4|q4|⟨q4,q8⟩|q4|q4|q4
     ·exfalso;linarith only[q3,q4]
     ·exfalso;linarith only[j0,q4]
     ·linarith only[o6,o7,o2,o8,o4,o9,t6,t5,t4,ut,erz,t0,y0,q3,q4]
     ·linarith only[o6,o7,o8,o4,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q3,q8]
     ·linarith only[o6,o7,o2,o9,t6,t5,ut,ue,erz,hz.hw,t0,y0,q3,j8,q4]
     ·linarith only[o6,o7,o8,o4,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q3,q4]
     ·linarith only[o6,o7,o8,o4,o9,t6,t5,t4,ut,ezr,erz,t0,y0,q3,q4]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with q0|⟨q0,q9,j5,j1,f8,g4⟩
   ·rcases h.fix with q3|⟨q3,j0,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exfalso;linarith only[o4,ez,kwz,tf,q4]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
      ·linarith only[o6,o7,o3,o8,h.q.hK,t6,t5,o1,ut,kwz,y0,q0,q3,q1]
      ·linarith only[o6,o7,o3,o8,h.b0,h.so,t5,o1,ut,y0,q0,q3,q4,q1]
    ·rcases h.uCases with q4|⟨q4,q8,j6,j2,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
      ·exfalso;linarith only[o4,ez,kwz,tf,q1]
      ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
       ·exfalso;linarith only[q3,q4,q2]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
        ·linarith only[o6,o7,o3,o8,h.q.hK,t6,t5,o1,kwz,y0,q0,q4,q2,q5]
        ·linarith only[o6,o7,o3,o8,h.b0,h.so,t5,o1,y0,q0,q4,q1,q2,q5]
     ·rcases h.cash67 with q1|⟨q1,j3⟩
      ·exfalso;linarith only[q3,q1]
      ·linarith only[o6,o7,o3,o8,t6,t5,uk,kwz,tf,y0,q0,q3,q4,j6,j3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q3|⟨q3,j0⟩
    ·linarith only[o6,o7,o8,t6,t5,o1,y8,tf,y0,q0,j1,g4,ve,q3]
    ·linarith only[o6,o7,o8,t6,t5,o1,y8,kz,tf,y0,q0,g4,ve,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o7:=h.q.hL;have o8:=h.q.hi;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f2,j7⟩|⟨f2,j7⟩
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases hf with q3|q3
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,o3,o8,h.q.ha,t7,t8,t5,o1,y8,un,av,cm,hg,j7,q3,q4]
     ·linarith only[o7,o3,o8,t7,t8,t5,o1,y8,un,uv,cm,hg,f2,j7,q4]
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,o3,o8,h.q.ha,t7,t8,t5,o1,y8,ut,av,cm,hg,f2,j7,q4]
     ·linarith only[o7,o3,o8,t7,t8,t5,o1,y8,un,uv,cm,hg,f2,j7,q4]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·rcases hf with q4|q4
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,o3,o8,h.q.ha,t7,t8,t5,o1,av,cm,hg,j7,q0,q9,q4,q1]
      ·linarith only[o7,o3,o8,t7,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,o3,o8,h.q.hv.1,h.q.ha,t7,t8,t5,o1,av,cm,hg,f2,j7,q0,q1]
      ·linarith only[o7,o3,o8,t7,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
  ·linarith only[o7,o8,t7,t8,t5,o1,ut,uv,cm,hg,ie,gr,her,f2,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o8:=h.q.hi;have t5:=h.cz;have t6:=h.bi;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,hL,wax0,wax1,q0]
    ·linarith only[o6,o3,o8,t7,t8,t5,o1,y8,un,uv,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[o6,o3,o8,t7,t8,t5,o1,y8,un,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·rcases step53 k (9) with q4|q4
      ·exfalso;linarith only[o4,o5,t7,t8,hg,hk,wax0,q0,q4]
      ·rcases h.cash67 with q1|⟨q1,j3⟩
       ·linarith only[o6,o3,o5,t6,t5,o1,ut,hg,hk,wax0,wax1,wax3,q0,q3,q4,q1]
       ·linarith only[o6,o3,o5,t6,t5,uv,av,hg,hk,wax0,wax1,wax3,q0,q3,q4,q1,j3]
     ·rcases step53 k (10) with q4|q4
      ·linarith only[o6,o4,t7,t8,t5,o1,um,ut,ie,hk,q6,wax1,wax3,q3,q4]
      ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
       ·rcases h.fix with q2|⟨q2,j4,f6⟩
        ·linarith only[o6,h.q.he.1,o8,t6,t5,o1,ut,hk,q6,wax1,wax3,q3,q4,q1,q2]
        ·rcases h.cash67 with q5|⟨q5,f0⟩
         ·exfalso;linarith only[q2,q5]
         ·linarith only[o6,h.q.he.1,o8,t6,t5,um,av,hk,q6,wax1,wax3,q3,q4,q1,f6,f0]
       ·have vr:=hv q1
        linarith only[o6,o8,t7,t8,t5,o1,y8,ie,hk,q6,wax1,wax3,q3,q1,g2]
   ·linarith only[o6,o8,t6,t8,t5,o1,ut,uk,ur,ue,hk,rv,q6,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o8,h.q.ha,t7,t8,t5,o1,y8,av,ur,ue,cm,hs,rv,lmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j0⟩
    ·linarith only[o3,o8,o5,t7,t8,t5,o1,ut,uv,cm,hk,lmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
     ·exfalso;linarith only[q6,q4]
     ·linarith only[o8,t6,t8,t5,o1,ut,uk,ur,ue,hk,rv,q6,y,q3,j0,q8]
     ·linarith only[o8,t6,t8,t5,o1,ut,uk,ur,ue,hk,rv,y,q3,j0,q4,q8]
     ·linarith only[o8,t6,t8,t5,o1,ut,uk,ur,ue,cm,hk,rv,y,q3,j0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have t1:=h.q.ha;have t5:=h.cz;have t6:=h.bi;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f3⟩|⟨q6,f3⟩|⟨q6,f3⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·linarith only[o6,o4,t7,t8,t5,o1,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q0|q0
    ·linarith only[o6,o7,o4,t7,t5,o1,y8,un,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases h.uCases with q4|⟨q4,q8,j6,j2,g6⟩
      ·linarith only[o6,o7,o8,t7,t8,t5,o1,y8,la,high.eq,q6,wax0,wax1,q0,q3,q4]
      ·linarith only[o6,o7,o3,o8,t7,t8,t5,o1,um,hg,high.eq,wax0,wax1,q3,q8,j6]
     ·linarith only[o6,o7,o3,o8,t7,t8,t5,o1,y8,hg,high.eq,wax0,wax1,q3,j0,g8]
   ·linarith only[o6,o2,o8,o4,t7,t5,o1,y8,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q3|q3
     ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,high.eq,wax0,q3]
     ·linarith only[o6,o7,o4,t1,t7,t5,o1,ut,av,hg,la,high.eq,wax0,wax2,q0,q3]
    ·linarith only[o6,o7,o2,o8,t7,t8,t5,o1,ut,av,ie,high.eq,q6,wax0,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
    ·rcases h.cash67 with q3|⟨q3,j0⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[o6,o2,o8,t6,t5,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q9,j0]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exfalso;linarith only[o3,o4,o5,t1,hg,lm,q3]
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[t1,hg,high.eq,q9,q3,q4]
      ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
       ·rcases step53 p (185) with q2|q2
        ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
         ·rcases step53 k (53) with q7|q7
          ·rcases step53 p (158) with j9|j9
           ·exfalso;linarith only[o3,o4,o5,high.eq,q6,wax0,q9,j1,q5,j9]
           ·linarith only[o6,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,q4,q1,q5,q7,j9]
          ·linarith only[o6,o3,t1,t6,t5,ut,q6,wax0,wax1,wax2,q0,j1,q1,q2,q5,q7]
         ·linarith only[o6,o2,o8,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,j1,q1,q5]
        ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
         ·rcases step53 p (194) with q7|q7
          ·rcases step53 k (53) with j9|j9
           ·linarith only[o6,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,q4,q1,q2,q5,j9]
           ·linarith only[o6,o3,t1,t6,t5,ut,q6,wax0,wax1,wax2,q0,j1,q1,q5,q7,j9]
          ·linarith only[o6,o8,t1,t6,t5,ut,q6,wax0,wax1,wax2,q0,j5,q4,q1,q5,q7]
         ·linarith only[o6,o2,o8,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,q2,q5]
       ·linarith only[o6,o3,o8,t6,t5,y8,high.eq,high.w2,q6,wax0,wax1,wax2,j1,q1,j3,g2]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases step53 b (0) with q4|q4
      ·rcases step53 i (0) with q1|q1
       ·rcases step53 k (53) with q2|q2
        ·exfalso;linarith only[lm,high.eq,q6,wax0,q9,q3,q1,q2]
        ·rcases step53 p (194) with q5|q5
         ·rcases step53 a (0) with q7|q7
          ·exfalso;linarith only[o3,high.eq,q6,wax0,j1,q3,q1,q2,q5,q7]
          ·linarith only[o6,o3,o8,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q3,q4,q2,q7]
         ·linarith only[o6,o3,o8,t1,t5,ut,hg,high.eq,wax0,wax1,wax2,q0,q3,q4,q2,q5]
       ·exfalso;linarith only[o3,q9,q3,q1]
      ·exfalso;linarith only[o3,t6,q9,q3,q4]
     ·exfalso;linarith only[o3,o8,high.w2,j5,q3,j0]
    ·linarith only[o6,o2,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
    ·linarith only[o6,o2,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o6,o7,o4,o5,t6,t5,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o6,o7,o4,o5,t6,t5,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,o2,o8,t7,t8,t5,o1,y8,av,lm,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,o2,o8,t7,t8,t5,o1,y8,av,lm,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,o2,o8,t7,t8,t5,o1,y8,av,lm,la,high.eq,high.w2,q6,f3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF6463x73tr10
section ProofsLocalPay71PriceProofF6463x69p3r0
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
theorem pay71PriceProofF6463x69p3r0:Rules53 .f 64 ⟨20000000100,20000000100,-19999999900,837679205,16486618872,-17324297676,-382635574,0,2861044976,120,1033445502,6020340415,-10199764062,10,635544644,753698451,179883011⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have o9:=h.q.hr;have t2:=h.q.hX;have t4:=h.limit;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o6,o8,t5,o1,y8,h.oddLimit,un,ue,yn,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[o6,o7,t2,o2,o4,o5,t5,o1,um,ut,erz,az,t0,y0,q0]
   ·linarith only[o6,o7,t2,o2,o4,o5,o9,t5,h.pay.floor,av,ezr,erz,t0,y0,q9]
   ·rcases h.zeros60 with ⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩
    ·linarith only[o6,o7,t2,o2,o4,o5,t5,um,ezr,erz,az,t0,y0,q0,j0]
    ·linarith only[o6,o7,t2,o4,o5,t5,t4,re,ut,ez,t0,y0,q0,q3,j0]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,q8⟩|q4|q4|q4
     ·exfalso;linarith only[q3,q4]
     ·exfalso;linarith only[j0,q4]
     ·linarith only[o6,o7,t2,o2,o4,o9,t5,ut,erz,t0,y0,q3,f1,j8,q4]
     ·rcases step53 a (23) with q1|q1
      ·rcases step53 r (10) with q2|q2
       ·linarith only[o6,o7,t2,o2,o4,o5,t5,t4,ut,erz,t0,y0,q3,q4,q2]
       ·linarith only[o6,o7,t2,o2,o4,t5,ut,ez,erz,t0,y0,q3,q4,q1,q2]
      ·linarith only[o6,o7,t2,o2,o4,t5,t4,h.pay.floor,ut,ez,erz,t0,y0,q3,q1]
     ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,y8,ut,ezr,t0,y0,q4,q8]
     ·linarith only[o6,o7,t2,o2,o4,o5,t5,ut,az,hz.hw,t0,y0,q3,f1,q4]
     ·linarith only[o6,o7,t2,o2,o4,o5,t5,t4,y8,ut,ezr,hz.hw,t0,y0,q4]
     ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,ut,ezr,hz.hw,t0,y0,q3,q4]
    ·linarith only[o6,o7,t2,o4,o5,t5,t4,y8,un,ez,ezr,t0,y0,q0,j8]
    ·linarith only[o6,o7,t2,o4,o5,t5,ut,ez,az,hz.hw,t0,y0,q3,f1,j8]
    ·rcases h.neg hz with q4|⟨q4,q8⟩
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[j0,q1]
      ·linarith only[o6,o7,t2,o2,o4,o5,t5,t4,ut,erz,t0,y0,q3,j8,q1]
      ·linarith only[o6,o7,t2,o4,o5,o9,t5,t4,ut,ezr,hz.hw,t0,y0,q3,j3]
      ·linarith only[o6,o7,t2,o2,o5,o9,t5,ut,ezr,hz.hw,t0,y0,q3,j8,q1]
      ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,ut,ezr,hz.hw,t0,y0,q3,q1]
      ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,ut,ezr,hz.hw,t0,y0,q3,q1]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[j0,q1]
      ·linarith only[o6,o7,t2,o2,o8,o9,t5,t4,y8,un,ezr,t0,y0,q4,q1]
      ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,y8,ut,ezr,t0,y0,q4,j3]
      ·linarith only[o6,o7,t2,o2,o5,h.q.ha,t5,y8,un,av,ezr,t0,y0,q4,q1]
      ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,y8,ut,ezr,t0,y0,q4,q1]
      ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,y8,un,ezr,t0,y0,q4,q1]
    ·rcases h.zero67 with q4|q4|q4|⟨q4,q8⟩|q4|q4|q4
     ·exfalso;linarith only[q3,q4]
     ·exfalso;linarith only[j0,q4]
     ·linarith only[o6,o7,t2,o2,o4,o5,t5,t4,ut,erz,t0,y0,q3,j8,q4]
     ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,y8,ut,ezr,t0,y0,q4,q8]
     ·linarith only[o6,o7,t2,o2,o5,o9,t5,ut,ezr,hz.hw,t0,y0,q3,j8,q4]
     ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,ut,ezr,hz.hw,t0,y0,q3,q4]
     ·linarith only[o6,o7,t2,o2,o5,o9,t5,t4,ut,ezr,hz.hw,t0,y0,q3,q4]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases h.neg hz with q3|⟨q3,j0⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exfalso;linarith only[o4,ez,kwz,tf,q4]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
      ·linarith only[o6,o7,t2,o3,h.q.hK,t7,t8,t5,o1,ut,ez,y0,q0,q3,q1]
      ·rcases h.vCases with q2|⟨q2,j4,f6,f7,y2,g9⟩
       ·rcases h.zeros60 with ⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0,f9,g1⟩|⟨q5,f0,f9,g1⟩|⟨q5,f0,f9,g1⟩|⟨q5,f0,f9,g1⟩|⟨q5,f0,f9,g1⟩
        ·exfalso;linarith only[q0,q5]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
         ·rcases step53 r (16) with j9|j9
          ·linarith only[o6,o7,t2,h.q.hK,t5,o1,ut,tf,y0,q0,q3,q4,q2,j9]
          ·linarith only[o6,o7,t2,o8,t5,o1,ut,ay,ez,y0,q0,q1,q2,f0,q7,j9]
         ·rcases step53 w (0) with j9|j9
          ·linarith only[o6,o7,t2,o2,o8,t5,o1,ut,y0,q0,q4,q1,q2,j9]
          ·linarith only[o6,o7,t2,o3,o4,t7,t8,t5,o1,ut,ez,tf,y0,q0,j9]
        ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,ut,tf,y0,q0,q2,f0,f9]
        ·linarith only[o6,o7,t2,o3,t7,t8,t5,ut,ez,tf,y0,q0,q2,f0,f9,g1]
        ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,ut,tf,y0,q0,q2,f0,f9]
        ·linarith only[o6,o7,t2,o3,o4,t7,t8,t5,ut,ez,tf,y0,q0,f0,f9,g1]
        ·linarith only[o6,o7,t2,o4,o5,t7,t8,t5,ut,ez,tf,y0,q0,f0,f9,g1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[o6,o7,t2,o8,t5,o1,y8,tf,y0,q3,q2,f7,g9,ve]
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exfalso;linarith only[o3,o4,tf,j0,q4]
     ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
       ·linarith only[o6,o7,t2,o3,o8,t5,o1,ut,y0,q0,q3,j0,q1,q2]
       ·linarith only[o6,o7,t2,o8,t5,o1,ut,kwz,y0,q0,q3,q4,q1,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
       rcases splitGap53 h.q.hp (by decide) (8) with q2|q2
       ·exfalso;linarith only[tf,j0,q1,ve,q2]
       ·linarith only[o6,o7,t2,o8,t5,o1,y8,kz,y0,j0,q1,g2,ve,q2]
   ·rcases h.uCases with q3|⟨q3,j0,f1,j8,g3⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exfalso;linarith only[o4,ez,kwz,tf,q4]
     ·linarith only[o6,o7,t2,o3,o8,t7,t8,t5,o1,kwz,y0,q0,q9,q3,q4]
    ·rcases h.cash67 with q4|⟨q4,q8⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[o6,o7,t2,o3,o8,t5,uk,az,tf,y0,q0,q9,q3,f1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f2,j7⟩|⟨f2,j7⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q3|q3
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,j7,q0,q3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,f2,j7,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,j7,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,cm,gr,her,f2,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o6:=h.q.hc;have o8:=h.q.hi;have t5:=h.cz;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o3,o8,t7,t8,t5,o1,un,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o8,t7,t8,t5,o1,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t7,t8,t5,o1,y8,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o8,t7,t8,t5,o1,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j5,j1,f8,g4⟩
    ·rcases step53 w (0) with q3|q3
     ·linarith only[o6,o8,t5,o1,y8,un,uk,ue,hk,q6,wax0,wax1,wax2,q0,q3]
     ·linarith only[o6,o3,o4,t7,t8,t5,o1,re,ut,ue,hs,q6,wax0,wax1,wax2,q3]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exfalso;linarith only[o3,vr,q3]
     ·linarith only[o6,o3,o8,t7,t8,t5,o1,y8,hk,q6,wax0,wax1,wax2,q0,g4,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o3,o8,h.q.ha,t7,t8,t5,o1,y8,un,av,ue,cm,hs,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j0⟩
    ·linarith only[o3,o8,t7,t8,t5,o1,un,ut,uv,cm,hk,lmu,xmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
     ·exfalso;linarith only[q6,q4]
     ·linarith only[o3,o8,t7,t8,t5,o1,y8,ut,ue,hk,rv,xmu,q6,y,q3,j0,q8]
     ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
      ·rcases step53 w (0) with q2|q2
       ·linarith only[o8,t5,o1,y8,un,uk,ue,hk,xmu,y,q3,j0,q4,q8,q1,q2]
       ·linarith only[o3,o4,t7,t8,t5,o1,re,ut,ue,hs,xmu,y,q3,j0,q4,q8,q2]
      ·have vr:=hv q1
       rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
       ·exfalso;linarith only[o3,vr,q2]
       ·linarith only[o3,o8,t7,t8,t5,o1,y8,hk,xmu,y,q3,j0,q4,q8,q1,g2,q2]
     ·linarith only[o3,o8,t7,t8,t5,o1,y8,ut,ue,cm,hk,rv,xmu,y,q3,j0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have t1:=h.q.ha;have t2:=h.q.hX;have t5:=h.cz;have t7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f3⟩|⟨q6,f3⟩|⟨q6,f3⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o4,o5,t1,t7,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o4,o5,t1,t7,h.so,hg,hw,high.eq,wax0]
   ·linarith only[o6,t2,o3,o4,t1,t7,t5,o1,y8,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (28) with q0|q0
    ·linarith only[o6,o7,t2,o3,o4,t1,t7,t5,o1,y8,av,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[o6,o7,t2,o3,o8,t7,h.so,t5,o1,un,ut,uv,q6,wax0,wax1,q0]
   ·linarith only[o6,o3,o8,o4,t1,t7,t5,o1,y8,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[o6,o7,o3,o8,o4,t7,t5,o1,y8,un,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
    ·rcases h.cash67 with q3|⟨q3,j0⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[o6,t2,o8,t5,uv,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q9,j0]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exfalso;linarith only[o3,o4,o5,t1,hg,lm,q3]
     ·rcases step53 p (158) with q4|q4
      ·linarith only[o6,t2,o3,o4,o5,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,j1,q4]
      ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
       ·rcases step53 a (0) with q2|q2
        ·linarith only[o6,t2,o4,t5,ut,ie,high.eq,high.w2,q6,wax0,wax1,wax2,q0,j1,q3,q2]
        ·rcases step53 k (53) with q5|q5
         ·linarith only[o6,t2,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,j5,q4,q1,q2,q5]
         ·linarith only[o6,t2,o3,o5,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q1,q2,q5]
       ·linarith only[o6,t2,o3,o5,t5,y8,high.eq,high.w2,q6,wax0,wax1,wax2,j1,q1,j3,g2]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases h.highCash64 high with ⟨q4,q8⟩|q4|⟨q4,q8,j6,j2⟩|⟨q4,q8,j6,j2⟩
      ·exfalso;linarith only[q0,q4]
      ·rcases step53 i (0) with q1|q1
       ·linarith only[o6,t2,o3,t5,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,q3,q4,q1]
       ·exfalso;linarith only[o3,q9,q3,q1]
      ·linarith only[o6,t2,o3,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q3,q8,j6,j2]
      ·rcases step53 i (0) with q1|q1
       ·linarith only[o6,t2,o3,t5,ut,lm,high.eq,high.w5,q6,wax0,wax1,wax2,q0,q3,j2,q1]
       ·exfalso;linarith only[o3,q9,q3,q1]
     ·exfalso;linarith only[o3,o8,high.w2,j5,q3,j0]
    ·linarith only[o6,t2,o3,o4,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
    ·linarith only[o6,t2,o3,o4,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
     ·linarith only[o6,o7,t2,o3,o4,o5,t5,h.pay.floor,av,lm,high.eq,high.w2,q6,wax0,y7,q9]
     ·linarith only[o6,o7,t2,o3,o4,t5,ut,ie,high.eq,high.w2,q6,wax0,y7,q0,j5,j1]
     ·linarith only[o6,o7,t2,o3,t5,ut,uv,ie,high.eq,high.w2,high.w5,q6,wax0,y7,q0,j1]
     ·linarith only[o6,o7,t2,o4,o5,t5,ut,ie,lm,high.eq,q6,wax0,y7,q0,q9,j1]
     ·linarith only[o6,o7,t2,o3,o4,t5,ut,ie,lm,high.eq,q6,wax0,y7,q0,q9,j1]
    ·linarith only[o6,o7,t2,o3,o4,t5,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o3,o8,t7,t5,o1,y8,un,av,lm,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o3,o8,t7,t5,o1,y8,un,av,lm,la,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o3,o8,t7,t5,o1,y8,un,av,lm,la,high.eq,high.w2,q6,f3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x69p3r0
section ProofsLocalPay71PriceProofF6463x69p1r1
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
theorem pay71PriceProofF6463x69p1r1:Rules53 .f 64 ⟨3478357827,2970412758,-4395489036,754966188,1959427733,-2714393521,-278331918,0,623850613,4395489256,60847223,323454181,-1358904068,10,75195590,4792405,34791490⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have o9:=h.q.hr;have t2:=h.q.hX;have t4:=h.limit;have t5:=h.cz;have t6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o6,o8,h.q.hs,t6,t5,o1,y8,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[o6,o7,t2,o2,o4,t6,t5,o1,um,ut,ez,erz,az,t0,y0,q0]
   ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,h.pay.floor,av,ez,ezr,erz,t0,y0,q9]
   ·rcases h.zeros60 with ⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩|⟨q3,j0,f1,j8⟩
    ·linarith only[o6,o7,t2,o2,o4,o9,t6,t5,av,ez,ezr,erz,t0,y0,q0,j0]
    ·linarith only[o6,o7,t2,o8,t6,t5,t4,y8,un,uv,ez,ezr,t0,y0,q0,j0]
    ·linarith only[o6,o7,t2,o2,o4,o5,t6,t5,t4,ut,ezr,erz,t0,y0,q3,j8]
    ·linarith only[o6,o7,t2,o3,h.b0,t6,t5,t4,y8,un,ez,ezr,erz,t0,y0,j8]
    ·linarith only[o6,o7,t2,o4,o9,t6,t5,ut,ez,ezr,erz,t0,y0,q3,f1,j8]
    ·rcases h.vCases with q4|⟨q4,q8,j6,j2,g6,y1⟩
     ·rcases h.neg hz with q1|⟨q1,j3⟩
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
       ·exfalso;linarith only[q3,q2]
       ·exfalso;linarith only[j0,q2]
       ·linarith only[o6,o7,t2,o2,o4,o5,o9,t6,t5,t4,ut,erz,t0,y0,q3,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,t4,ut,ez,erz,t0,y0,q3,q4,q2,j4]
       ·linarith only[o6,o7,t2,o2,o5,o9,t6,t5,ut,erz,t0,y0,q3,j8,q4,q2]
       ·linarith only[o6,o7,t2,o5,o9,t6,t5,t4,ut,ez,erz,t0,y0,q3,q4,q2]
       ·linarith only[o6,o7,t2,o9,t6,t5,t4,ut,ez,erz,hz.hw,t0,y0,q3,q4,q2]
      ·linarith only[o6,o7,t2,t6,t5,t4,re,ut,ue,t0,y0,q0,q3,j8,q4,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[o6,o7,t2,o8,t6,t5,y8,t0,y0,q0,j8,q4,q8,y1,ve,vr]
    ·linarith only[o6,o7,t2,o8,t6,t5,t4,y8,un,uv,ez,ezr,t0,y0,q0,j8]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with q0|⟨q0,q9,j5,j1,f8,g4⟩
   ·rcases h.fix with q3|⟨q3,j0,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exfalso;linarith only[o4,ez,kwz,tf,q4]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
      ·linarith only[o6,o7,t2,o3,o8,t6,h.so,t5,o1,ut,kwz,y0,q0,q3,q1]
      ·linarith only[o6,o7,t2,o3,o8,t6,h.so,t5,o1,ut,y0,q0,q3,q4,q1]
    ·rcases h.uCases with q4|⟨q4,q8,j6,j2,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
      ·exfalso;linarith only[o4,ez,kwz,tf,q1]
      ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
       ·exfalso;linarith only[q3,q4,q2]
       ·linarith only[o6,o7,t2,o3,o8,t6,h.so,t5,o1,kwz,y0,q0,q4,q1,q2]
     ·rcases h.cash67 with q1|⟨q1,j3⟩
      ·exfalso;linarith only[q3,q1]
      ·linarith only[o6,o7,t2,o3,o8,t6,t5,uk,kwz,tf,y0,q0,f1,q4,j6,j3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q3|⟨q3,j0⟩
    ·linarith only[o6,o7,t2,o8,t6,t5,o1,y8,tf,y0,q0,j1,g4,ve,q3]
    ·linarith only[o6,o7,t2,o8,t6,t5,o1,y8,kz,tf,y0,q0,g4,ve,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o7:=h.q.hL;have o8:=h.q.hi;have t2:=h.q.hX;have t5:=h.cz;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f2,j7⟩|⟨f2,j7⟩
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases hf with q3|q3
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,t2,o2,o8,h.b0,t8,t5,o1,y8,un,av,cm,hg,ie,j7,q3,q4]
     ·linarith only[o7,t2,o8,h.bi,t8,t5,o1,y8,ut,uv,cm,hg,ie,f2,j7,q4]
    ·rcases more (by omega) with q4|q4
     ·linarith only[o7,t2,o2,o8,h.b0,t8,t5,o1,y8,un,av,cm,hg,ie,f2,j7,q4]
     ·linarith only[o7,t2,o8,h.bi,t8,t5,o1,y8,ut,uv,cm,hg,ie,f2,j7,q4]
   ·rcases h.cash67 with q3|⟨q3,j0⟩
    ·exfalso;linarith only[q0,q3]
    ·rcases hf with q4|q4
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,t2,o2,o8,h.q.ha,h.b0,t8,t5,o1,av,cm,hg,j7,q0,q9,q4,q1]
      ·linarith only[o7,t2,o2,o8,h.bi,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
     ·rcases more (by omega) with q1|q1
      ·linarith only[o7,t2,o2,o8,h.q.ha,h.b0,t8,t5,o1,av,cm,hg,f2,j7,q0,q9,q1]
      ·linarith only[o7,t2,o2,o8,h.bi,t8,t5,o1,um,cm,hg,f2,j7,q0,q9,q1]
  ·linarith only[o7,t2,o8,h.bi,t8,t5,o1,ut,uv,cm,hg,ie,gr,her,f2,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o6:=h.q.hc;have o8:=h.q.hi;have t5:=h.cz;have t6:=h.bi;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.ha,h.b0,t8,t5,o1,y8,av,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o8,t6,t8,t5,o1,y8,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.ha,h.b0,t8,t5,o1,y8,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o8,t6,t8,t5,o1,y8,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o2,o8,h.q.ha,h.b0,t8,t5,o1,y8,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·linarith only[o6,h.q.he.2,t6,t8,t5,o1,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0,q3]
     ·linarith only[o6,o2,o8,t6,t8,t5,o1,um,ut,ie,hk,q6,wax1,wax2,wax3,q3]
   ·linarith only[o6,o8,t6,t8,t5,o1,y8,un,ur,ie,hk,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o2,o8,h.q.ha,t6,t8,t5,o1,y8,av,ur,cm,ie,hs,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j0⟩
    ·linarith only[h.q.he.2,o8,t6,t8,t5,o1,ut,uv,cm,ie,hk,lmu,xmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
     ·exfalso;linarith only[q6,q4]
     ·linarith only[o8,t6,t8,t5,o1,y8,un,ur,ie,hk,rv,xmu,q6,y,q3,j0,q8]
     ·linarith only[o8,t6,t8,t5,o1,y8,un,ur,ie,hk,rv,xmu,y,q3,j0,q4,q8]
     ·linarith only[o2,o8,t6,t8,t5,o1,ut,ur,cm,ie,hk,rv,xmu,y,q0,q3,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o7:=h.q.hL;have o8:=h.q.hi;have t1:=h.q.ha;have t2:=h.q.hX;have t5:=h.cz;have t6:=h.bi;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f3⟩|⟨q6,f3⟩|⟨q6,f3⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,hw,high.eq,wax0]
   ·linarith only[o6,t2,o4,t7,t8,t5,o1,y8,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q0|q0
    ·linarith only[o6,o7,t2,o4,t7,t8,t5,o1,y8,un,av,hg,ie,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases h.uCases with q4|⟨q4,q8,j6,j2,g6⟩
      ·rcases step53 k (35) with q1|q1
       ·linarith only[o6,o7,t2,o4,t7,t8,t5,o1,y8,ie,q6,wax0,wax1,q0,q4,q1]
       ·linarith only[o6,o7,t2,o2,o8,t6,t5,o1,y8,q6,wax0,wax1,q0,q3,q4,q1]
      ·linarith only[o6,o7,t2,o2,o8,t7,t8,t5,o1,um,hg,high.eq,wax0,wax1,q3,q8,j6]
     ·linarith only[o6,o7,t2,o8,t7,t8,t5,o1,y8,hg,ie,high.eq,wax0,wax1,q3,j0,g8]
   ·linarith only[o6,o2,o8,t7,t8,t5,o1,y8,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q3|q3
     ·exfalso;linarith only[o4,o5,t1,t7,t8,hg,high.eq,wax0,q3]
     ·rcases h.vCases with q4|⟨q4,q8,j6,j2,g6,y1⟩
      ·linarith only[o6,o7,o8,t7,t5,o1,ut,av,hg,la,high.eq,wax0,wax1,wax2,q0,q3,q4]
      ·exfalso;linarith only[o3,hg,high.eq,wax0,q0,q8,j2]
    ·rcases h.uCases with q3|⟨q3,j0,f1,j8,g3⟩
     ·linarith only[o6,o7,o2,o8,t6,t8,t5,o1,y8,ie,q6,wax0,wax1,wax2,q0,q3]
     ·linarith only[o6,o7,o2,o8,t7,t8,t5,o1,um,uv,hg,high.eq,wax0,wax1,wax2,j0,f1]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1⟩|⟨q0,q9,j5,j1,f8⟩|⟨q0,q9,j5,j1,f8⟩
    ·rcases h.cash67 with q3|⟨q3,j0⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[o6,t2,o2,o8,t6,t5,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q0,j0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[o4,o5,t1,hg,lm,high.eq,q9,q4]
      ·rcases h.vCases with q1|⟨q1,j3,f4,f5,g7,g2⟩
       ·linarith only[o6,t2,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,j5,j1,q3,q4,q1]
       ·exfalso;linarith only[o3,o5,hg,high.eq,high.w2,q3,q1,j3]
     ·rcases h.vCases with q4|⟨q4,q8,j6,j2,g6,y1⟩
      ·rcases h.highCash64 high with ⟨q1,j3⟩|q1|⟨q1,j3,f4,f5⟩|⟨q1,j3,f4,f5⟩
       ·exfalso;linarith only[q0,q1]
       ·linarith only[o6,t2,o2,o8,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q3,q4,q1]
       ·linarith only[o6,t2,o2,o8,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q4,j3,f5]
       ·linarith only[o6,t2,o8,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q3,q4,f4,f5]
      ·linarith only[o6,t2,o8,t6,t5,y8,ie,high.eq,q6,wax0,wax1,wax2,j1,q3,q4,q8,y1]
    ·rcases h.vCases with q3|⟨q3,j0,f1,j8,g3,g8⟩
     ·rcases step53 k (53) with q4|q4
      ·exfalso;linarith only[o3,lm,high.eq,q6,wax0,q9,q3,q4]
      ·linarith only[o6,t2,o8,t1,t6,t5,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,j1,q3,q4]
     ·exfalso;linarith only[o3,o8,high.w2,j5,q3,j0]
    ·linarith only[o6,t2,o2,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
    ·linarith only[o6,t2,o2,o4,t6,t5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,j1]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o6,o7,t2,o2,t6,t5,y8,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[o6,o7,t2,o2,t6,t5,y8,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,t1,t6,t8,t5,o1,y8,av,lm,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,t1,t6,t8,t5,o1,y8,av,lm,high.eq,high.w2,q6,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o7,t2,o2,o8,o4,t1,t6,t8,t5,o1,y8,av,high.eq,high.w2,q6,f3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x69p1r1
