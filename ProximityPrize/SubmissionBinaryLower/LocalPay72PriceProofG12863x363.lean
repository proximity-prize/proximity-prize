import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofG12863x363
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
theorem pay72PriceProofG12863x363:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ 326579925:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t8:=h.q.hX;have w0:=h.limit;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q3,f7,g7⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩
  ·have fee73:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩
   ·linarith only[t3,t5,w1,o8,o5,un,ue,ezr,erz,kz,q1,q3,f7,g7,j7]
   ·linarith only[t3,t5,o8,o5,un,ue,ezr,erz,kz,q1,q3,f7,g7,j7,f6]
  ·have fee73:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.fix with q0|⟨q0,j0,j4⟩
   ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j6⟩
    ·rcases h.noGPay with q5|⟨q5,q9⟩|q5
     ·exfalso;linarith only[o9,t1,t2,w4,w6,az,hz.hw,q1,q5]
     ·exfalso;linarith only[q0,q5]
     ·rcases h.zeros60 with ⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q2,q5,j3]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,f0,j5,q7]
       ·linarith only[t3,t4,t8,o9,t1,w1,w0,o7,ut,ez,erz,q1,q3,q0,q2,q7]
       ·linarith only[t3,t4,t8,o9,t6,w1,w0,o5,un,ezr,erz,q1,q3,q2,q7,f1]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,f0,q7]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q7]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q7]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,o5,ut,ez,ezr,erz,q1,q3,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,o5,un,ezr,hz.hw,q1,q3,q2,j5,f1,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,o5,ut,ez,ezr,erz,q1,q3,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,o5,ut,ez,ezr,erz,q1,q3,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,w1,o5,un,ezr,erz,q1,q3,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
      ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,f0,j5]
      ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,j5,q7,f3,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,j1,f8]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,j1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        rcases h.zero67 with q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,q4]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,f3]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,q4]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,q4]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,q4]
      ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,re,ut,hz.hw,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,w1,w0,re,ut,ez,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,w1,re,ut,ez,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,w1,w0,re,ut,ez,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,w1,w0,re,ut,ez,erz,q1,q3,q0,q2,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,j5,q7,f3,j1]
         ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,q5,j5,q7,f1,g0,ve,vr]
    ·rcases h.noGPay with q5|⟨q5,q9⟩|q5
     ·exfalso;linarith only[o9,t1,t2,w4,w6,az,hz.hw,q1,q5]
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t3,t4,t8,o9,t1,t2,h.q.ha,ut,erz,az,q1,q3,q0,q2,j6,q5]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩|⟨q5,q9,j9⟩
     ·linarith only[t3,t4,t8,o9,t5,t1,h.q.ha,w1,av,erz,az,q1,q3,j4,q2,q9]
     ·linarith only[t3,t4,t8,o9,t5,t1,h.q.ha,av,erz,az,q1,q3,j4,q2,q9,j9]
  ·have fee73:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,w4,w6,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t5,t1,w1,av,yn,ya,erz,az,q1,q3,j0,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,t1,w1,h.oddLimit,ur,yn,erz,az,hz.hw,q1,q3,q6,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t0,t5,t1,w1,w0,o5,un,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,t6,w1,ut,ez,erz,q1,q3,q6,j6,j8,q9]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,w1,w0,re,ut,ue,ez,q1,q3,q0,q6,j8,q5,j3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q0,j8,q5,q9,g2,ve,vr,j3]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,w1,w0,re,ut,ue,ez,q1,q3,q0,q6,j8,q5,j3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q0,j8,q5,q9,g2,ve,vr,j3]
  ·have fee73:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,w4,w6,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t5,t1,w1,av,yn,ya,erz,az,q1,q3,j0,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,t1,w1,h.oddLimit,ur,yn,erz,az,hz.hw,q1,q3,q6,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t0,t5,t1,w1,w0,o5,un,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,t6,w1,ut,ez,erz,q1,q3,q6,j6,j8,q9]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,w1,w0,re,ut,ue,ez,q1,q3,q0,q6,j8,q5,j3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q0,j8,q5,q9,g2,ve,vr,j3]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,w1,w0,re,ut,ue,ez,q1,q3,q0,q6,j8,q5,j3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q0,j8,q5,q9,g2,ve,vr,j3]
  ·have fee73:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4⟩|⟨q0,j0,j4⟩|⟨q0,j0⟩
   ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
     ·exfalso;linarith only[t1,ez,kwz,q1,q5]
     ·rcases h.uCases with q8|⟨q8,j3,f0,j5,g8⟩
      ·rcases h.zeros60 with ⟨q7,f1⟩|⟨q7,f1⟩|⟨q7,f1,f9,g1⟩|⟨q7,f1,f9,g1⟩|⟨q7,f1,f9,g1⟩|⟨q7,f1,f9,g1⟩|⟨q7,f1,f9,g1⟩
       ·linarith only[t3,t4,t0,t5,w4,w6,w1,o8,q3,q0,j0,j4,q6,q5,q8,q7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·rcases step53 w (0) with j1|j1
         ·linarith only[t3,t4,t5,h.q.hK,w1,o8,o5,q3,q0,j0,j4,q6,q5,q8,j1]
         ·linarith only[t3,t4,t1,w4,w6,w1,o8,o5,ay,q3,q0,j0,j4,q5,q8,f1,q4,j1]
        ·rcases step53 w (0) with j1|j1
         ·linarith only[t3,t4,t5,h.q.hK,w1,o8,o5,q3,q0,j0,j4,q6,q5,q8,j1]
         ·linarith only[t3,t4,t0,t1,w4,w6,w1,o8,o5,ez,q1,q3,j0,j4,q8,j1]
       ·linarith only[t3,t4,t0,t1,w4,w6,w1,o5,o7,ez,q1,q3,j0,j4,q8,f1,f9]
       ·linarith only[t3,t4,t0,t5,w4,w6,w1,o5,q1,q3,j0,j4,q6,q8,f1,f9,g1]
       ·linarith only[t3,t4,t0,t1,w4,w6,w1,o5,o7,ez,q1,q3,j0,j4,q8,f1,f9]
       ·linarith only[t3,t4,t0,w4,w6,w1,o5,ez,q1,q3,j0,j4,q6,q8,f1,f9,g1]
       ·linarith only[t3,t4,t0,t1,w4,w6,w1,o5,ez,q1,q3,j0,j4,q8,f1,f9,g1]
      ·rcases h.fix with q7|⟨q7,f1,f9⟩
       ·exfalso;linarith only[j3,q7]
       ·linarith only[t3,t4,t0,t5,w1,o8,uk,q1,q3,j0,j4,q6,q5,q8,f0,f9]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
     rcases h.neg hz with q5|⟨q5,q9⟩
     ·linarith only[t3,t4,t5,w1,o8,o5,q1,q3,j0,j4,q6,j8,g3,ve,q5]
     ·linarith only[t3,t4,t5,w1,o8,o5,kz,q1,q3,j0,j4,q6,g3,ve,q9]
   ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
     ·exfalso;linarith only[t1,ez,kwz,q1,q5]
     ·rcases h.uCases with q8|⟨q8,j3,f0,j5,g8⟩
      ·rcases h.zeros60 with ⟨q7,f1⟩|⟨q7,f1⟩|⟨q7,f1,f9,g1⟩|⟨q7,f1,f9,g1⟩|⟨q7,f1,f9,g1⟩|⟨q7,f1,f9,g1⟩|⟨q7,f1,f9,g1⟩
       ·linarith only[t3,t4,t8,t0,t5,w4,w6,o8,q3,q0,j0,j4,q6,q5,q8,q7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·rcases step53 w (0) with j1|j1
         ·linarith only[t3,t4,t8,t5,h.q.hK,o8,o5,q3,q0,j0,j4,q6,q5,q8,j1]
         ·linarith only[t3,t4,t8,t1,w4,w6,o8,o5,ay,q3,q0,j0,j4,q5,q8,f1,q4,j1]
        ·rcases step53 w (0) with j1|j1
         ·linarith only[t3,t4,t8,t5,h.q.hK,o8,o5,q3,q0,j0,j4,q6,q5,q8,j1]
         ·linarith only[t3,t4,t8,t0,t1,w4,w6,o8,o5,ez,q1,q3,j0,j4,q8,j1]
       ·linarith only[t3,t4,t8,t0,t1,w4,w6,o5,o7,ez,q1,q3,j0,j4,q8,f1,f9]
       ·linarith only[t3,t4,t8,t0,t5,w4,w6,o5,q1,q3,j0,j4,q6,q8,f1,f9,g1]
       ·linarith only[t3,t4,t8,t0,t1,w4,w6,o5,o7,ez,q1,q3,j0,j4,q8,f1,f9]
       ·linarith only[t3,t4,t8,t0,w4,w6,o5,ez,q1,q3,j0,j4,q6,q8,f1,f9,g1]
       ·linarith only[t3,t4,t8,t0,t1,w4,w6,o5,ez,q1,q3,j0,j4,q8,f1,f9,g1]
      ·rcases h.fix with q7|⟨q7,f1,f9⟩
       ·exfalso;linarith only[j3,q7]
       ·linarith only[t3,t4,t8,t0,t5,o8,uk,q1,q3,j0,j4,q6,q5,q8,f0,f9]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
     rcases h.neg hz with q5|⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t5,o8,o5,q1,q3,j0,j4,q6,j8,g3,ve,q5]
     ·linarith only[t3,t4,t8,t5,o8,o5,kz,q1,q3,j0,j4,q6,g3,ve,q9]
   ·linarith only[t3,t4,t8,t5,w1,o8,ut,uv,uk,ez,kz,kwz,q3,q0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3,f7⟩|⟨q1,q3,f7⟩|⟨q1,q3⟩
  ·have fee73:=LocalBands73.low mix q1
   rcases hf with q0|q0
   ·rcases fee73 with ⟨q6,q2⟩
    ·linarith only[t4,t8,t5,t2,h.q.hK,w1,o8,o5,o7,uv,av,cm,hg,ie,q3,q0,q2]
   ·rcases fee73 with ⟨q6,q2⟩
    ·linarith only[t4,t8,t5,t1,t7,w4,w6,w1,o8,ut,av,cm,hg,ie,q1,q3,q0,q2]
  ·have fee73:=LocalBands73.one mix q1 (by decide)
   rcases hf with q0|q0
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,t5,t2,w4,w6,w1,o8,ut,uv,cm,hg,ie,q1,q3,q0,q6,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t5,t2,w4,w6,w1,o8,ut,uv,ie,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t5,t2,w4,w6,w1,o8,ut,uv,ie,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t5,t2,w4,w6,w1,o8,ut,uv,ie,q1,q3,q0,q5,q9,f0]
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,cm,hg,q1,q3,q0,q6,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q5,q9,f0]
  ·have fee73:=LocalBands73.middle mix q1 (by decide) hp
   rcases id hp with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[q1,q0]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·linarith only[t8,t5,w4,w6,w1,o8,ut,uv,cm,hg,ie,gr,her,q1,f7,j0,j6]
    ·exfalso;linarith only[q0,q6]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t4,t8,t5,t2,w1,o7,ut,uv,av,cm,ie,gr,her,hw,f7,q0,q2]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t8,t5,t2,w1,o7,ut,uv,av,cm,ie,gr,her,hw,q1,f7,j0]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t8,t5,t2,w1,o7,ut,uv,av,cm,ie,gr,her,hw,q1,q3,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hk,hL,hX,wax1,q0,q5,q9]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      linarith only[t3,t5,h.q.hv.2,w4,w6,w1,o8,ut,uv,hg,ie,hk,hL,hX,wax1,q0,q8,j3]
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hk,wax1,wax2,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      linarith only[t3,t5,h.q.hv.2,w4,w6,w1,o8,ut,uv,hg,ie,hk,wax1,wax2,wax3,q0,q8,j5]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hk,wax1,wax2,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (31) with q7|q7
      ·linarith only[t3,h.q.he.2,h.q.hv.2,w4,w6,w1,o8,um,ut,hk,j2,wax1,wax2,wax3,q0,q6,j5,q7]
      ·rcases step53 w (42) with q4|q4
       ·rcases h.fix with j1|⟨j1,f8,y3⟩
        ·linarith only[t3,o9,t5,w1,o8,ut,ie,hk,j2,wax1,wax2,wax3,j5,q7,q4,j1]
        ·linarith only[t3,o9,t5,w1,o8,um,av,hk,j2,wax1,wax2,wax3,j5,q7,q4,f8,y3]
       ·rcases step53 k (21) with j1|j1
        ·linarith only[t3,t1,w4,w6,w1,o8,um,ut,ie,hk,j2,wax1,wax2,wax3,j5,q7,j1]
        ·linarith only[t3,t5,w4,w6,w1,o8,ut,uv,ie,hk,j2,wax1,wax2,wax3,j5,q4,j1]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,o9,t5,t7,h.q.hs,w4,w6,w1,o8,o5,av,hg,hk,rv,lmu,xmu,wax2,q0,j9]
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,o9,t5,h.q.hr,h.q.hs,w1,o8,o5,ut,uk,rv,j2,wax0,wax1,wax2,j9]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q6|q6
    ·linarith only[o9,t5,t1,t7,w4,w6,w1,o8,o5,av,cm,hk,hX,lmu2,xmu2,j2,y2,y,q0,q6]
    ·linarith only[o9,t5,t7,w4,w6,w1,o8,o5,un,av,cm,hk,lmu2,xmu2,xmu,j2,y2,y,q0,q6]
   ·rcases nearDiv53 nuq2 with q6|⟨q6,q2⟩
    ·rcases nu with q5|q5
     ·linarith only[o9,t5,t7,w4,w6,w1,o8,o5,un,av,cm,hs,xmu2,lmu,xmu,j2,y2,y,q0,q5]
     ·linarith only[t5,w4,w6,w1,o8,o5,ut,uv,cm,ie,hk,lmu2,xmu2,j2,y2,y,q0,q6,q5]
    ·rcases nu with q5|q5
     ·linarith only[o9,t5,t7,w4,w6,w1,o8,un,ut,av,cm,hs,rv,lmu,xmu,j2,y2,y,q2,q5]
     ·rcases h.bucket hg with q8|⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3⟩
      ·exfalso;linarith only[j2,q8]
      ·linarith only[o9,t5,h.q.hr,h.q.hs,w1,o8,o5,ut,uk,rv,xmu2,j2,y2,y,q6,q2,q5,j3]
      ·linarith only[o9,t5,h.q.hr,h.q.hs,w1,o8,o5,ut,uk,rv,xmu2,y2,y,q6,q2,q5,q8,j3]
      ·linarith only[o9,t5,h.q.hK,w4,w6,w1,o8,ut,ur,cm,hk,rv,xmu,y2,y,q6,q2,q5,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f4⟩|⟨j2,f4⟩|⟨j2,f4⟩
  ·have both73:=mainBands73 (by decide) (one j2) (mainY j2) (mainY j2)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[t1,h.q.hv.2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,h.q.hv.2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·linarith only[t3,t8,t1,t7,w4,w6,w1,o8,o5,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j4]
   ·rcases fee73 with ⟨q0,j0⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·linarith only[t3,t4,t8,t1,t7,w4,w1,o8,o5,av,hg,ie,la,high.eq,wax0,wax1,j0,q6]
     ·linarith only[t3,t4,t8,o9,t5,w4,w6,w1,o8,ut,av,ie,high.eq,j2,wax0,wax1,j0,q6]
   ·rcases fee73 with ⟨q0,j0,j4,j7⟩
    ·linarith only[t3,o9,t5,w4,w1,o8,o5,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,j7]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·rcases step53 r (89) with q6|q6
     ·linarith only[t3,t4,t1,t7,w4,w1,o8,o5,av,hg,ie,la,high.eq,wax0,wax1,wax2,j4,q6]
     ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
      ·rcases h.uCases with q8|⟨q8,j3,f0,j5,g8⟩
       ·rcases step53 a (0) with q7|q7
        ·linarith only[t3,t4,o9,t5,w1,o8,o5,high.eq,j2,wax0,wax1,wax2,j4,q6,q5,q8,q7]
        ·rcases step53 k (83) with q4|q4
         ·linarith only[t3,t4,t1,w4,w6,w1,o8,o5,ie,j2,wax0,wax1,wax2,j4,q6,q8,q4]
         ·linarith only[t3,t4,o9,t5,w1,o8,o5,hg,high.eq,wax0,wax1,wax2,j4,q5,q8,q7,q4]
       ·linarith only[t3,t4,o9,t5,w4,w6,w1,o8,um,hg,high.eq,wax0,wax1,wax2,j4,q5,j3,f0]
      ·linarith only[t3,t4,t5,w4,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax1,wax2,j4,q5,q9,g2]
   ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·linarith only[t3,t8,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax0,wax1,wax2,q0,q2,j9]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
      ·rcases step53 p (373) with q8|q8
       ·exfalso;linarith only[t0,t1,h.q.hv.2,high.eq,j2,wax0,j0,j7,q5,q8]
       ·linarith only[t3,t8,t0,t1,t7,w1,ut,hg,lm,high.w2,wax0,wax1,wax2,q0,j6,q5,q8]
      ·linarith only[t3,t8,t5,w1,ut,ie,high.eq,j2,wax0,wax1,wax2,q0,j0,j4,j7,j6,q5]
    ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·linarith only[t3,t8,t0,w1,ut,lm,high.eq,high.w5,j2,wax0,wax1,wax2,q0,j0,j7,q6,j9]
     ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax0,y7,q0,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t5,t1,w1,ut,high.eq,high.w2,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,t0,w1,ut,lm,high.eq,high.w5,j2,wax0,y7,q0,j0,j7,q6,q9]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
    ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax1,ge8,q0,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t5,t1,w1,ut,high.eq,high.w2,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,t0,w1,ut,lm,high.eq,high.w5,j2,wax1,ge8,q0,j0,j7,q6,q9]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,o9,t5,w4,w6,w1,o8,o5,un,av,lm,high.eq,high.w2,j2,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,o9,t5,w4,w1,o8,o5,ut,av,lm,la,high.eq,high.w2,j2,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,o9,t5,w4,w1,o8,o5,ut,av,lm,la,high.eq,high.w2,j2,f4,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x363
section ProofsLocalPay72PriceProofG12863x158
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
theorem pay72PriceProofG12863x158:MixRules62 .psi 128 ⟨24503415733,24503415733,-25898690696,4659179849,16470337116,-21129500965,-3799717669,0,652691346,30000005000,470939377,698386948,-8852753512,100,857763321,0,414670233⟩ 281612355:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t7:=h.q.ha;have w0:=h.limit;have w1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q3,f7,g7⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩
  ·have fee73:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩
   ·linarith only[t3,t5,w1,o8,o5,un,ue,ezr,erz,kwz,q1,q3,g7,j7]
   ·linarith only[t3,t5,o8,o5,un,ue,ezr,erz,kwz,q1,q3,g7,j7,f6]
  ·have fee73:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.fix with q0|⟨q0,j0,j4⟩
   ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j6⟩
    ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t3,t4,t5,w1,w0,ut,uv,rb,ez,ezr,q1,q3,q0,q2,q9]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,j3⟩|q8|q8|q8
      ·exfalso;linarith only[q0,q8]
      ·exfalso;linarith only[q9,q8]
      ·linarith only[t3,t4,o9,t5,t1,t6,w1,ut,erz,q1,q3,q0,q2,f2,q8]
      ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q8]
      ·linarith only[t3,t4,t1,t6,w1,w0,ut,ezr,erz,q1,q3,q0,q2,q8,j3]
      ·linarith only[t3,t4,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j9,q8]
      ·linarith only[t3,t4,t1,t2,t6,w1,w0,re,ut,erz,q1,q3,q0,q2,q8]
      ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q8]
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q0,q8]
      ·exfalso;linarith only[q9,q8]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[q9,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,o9,t5,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,o9,t2,t6,w1,w0,ut,erz,hz.hw,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t6,w1,w0,ut,ezr,erz,q1,q3,q0,q2,q8,q4,f3]
        ·linarith only[t3,t4,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j9,f2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q8,q4]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,t5,t1,t6,w1,ut,erz,q1,q3,q0,q2,q8,f1,q4]
        ·linarith only[t3,t4,o9,t2,t6,w1,w0,ut,erz,hz.hw,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q8,q4,f3]
        ·linarith only[t3,t4,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j9,f2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q8,q4]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,t5,t1,t6,w1,ut,erz,q1,q3,q0,q2,f2,q8,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,t5,t1,t6,w1,ut,erz,q1,q3,q0,q2,q8,q7,q4]
        ·linarith only[t3,t4,o9,t2,t6,w1,w0,ut,erz,hz.hw,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q8,q4,f3]
        ·linarith only[t3,t4,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j9,f2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q8,q4]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q7]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t5,t1,t6,w1,ut,erz,q1,q3,q0,q2,q8,q7]
       ·linarith only[t3,t4,t5,t1,t6,w1,ut,ue,erz,q1,q3,q0,q2,q8,f1]
       ·linarith only[t3,t4,t5,t1,t6,t7,w1,ut,erz,q1,q3,q0,q2,f2,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,ut,ue,erz,q1,q3,q0,q2,q8,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j9,q8,q7]
     ·linarith only[t3,t4,t1,t6,w1,re,ut,ez,erz,q1,q3,q0,q2,j9,f2]
     ·rcases h.noGPay with q8|⟨q8,j3⟩|q8
      ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q8]
      ·exfalso;linarith only[q0,q8]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[q9,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,o9,t5,t1,t6,w1,ut,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t1,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q3,q2,f3]
        ·linarith only[t3,t4,o9,w1,o5,un,ez,ezr,erz,hz.hw,q1,q3,q2,f2,q4]
        ·linarith only[t3,t4,o9,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q3,q2,q4]
        ·linarith only[t3,t4,o9,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q3,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,t5,t1,t6,w1,ut,ue,erz,q1,q3,q0,q2,f1,q4]
        ·linarith only[t3,t4,o9,w1,w0,ut,ez,ezr,erz,hz.hw,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4,f3]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,f2,q4]
        ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,o9,t2,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,f2,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,t5,t1,t6,w1,ut,ue,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,o9,w1,w0,ut,ez,ezr,erz,hz.hw,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4,f3]
        ·linarith only[t3,t4,o9,t2,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,f2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7]
     ·rcases h.noGPay with q8|⟨q8,j3⟩|q8
      ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q8]
      ·exfalso;linarith only[q0,q8]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[q9,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,o9,t5,t1,t6,w1,ut,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t1,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q3,q2,f3]
        ·linarith only[t3,t4,o9,w1,o5,un,ez,ezr,erz,hz.hw,q1,q3,q2,f2,q4]
        ·linarith only[t3,t4,o9,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q3,q2,q4]
        ·linarith only[t3,t4,o9,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q3,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,t5,t1,t6,w1,ut,ue,erz,q1,q3,q0,q2,f1,q4]
        ·linarith only[t3,t4,o9,w1,w0,ut,ez,ezr,erz,hz.hw,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,f2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,f2,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[q9,q4]
        ·linarith only[t3,t4,t5,t1,t6,w1,ut,ue,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,o9,w1,w0,ut,ez,ezr,erz,hz.hw,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,f2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t1,t2,t6,w1,w0,ut,erz,hz.hw,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q7]
    ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t3,t4,t5,w0,ut,uv,rb,ez,ezr,q1,q3,q0,q2,j6,q9]
     ·linarith only[t3,t4,o9,t1,t2,t6,w0,ut,erz,q1,q3,q0,q2,j6,f2]
     ·linarith only[t3,t4,t0,t5,t1,w0,o5,un,ezr,erz,q1,q3,q2,j6,f2]
     ·linarith only[t3,t4,t1,t6,re,ut,ez,erz,q1,q3,q0,q2,j6,j9,f2]
     ·linarith only[t3,t4,t0,t5,w0,un,rb,ez,ezr,q1,q3,q0,q2,j6,f2]
     ·linarith only[t3,t4,t0,t5,w0,o5,un,rb,ez,ezr,q1,q3,q2,j6,f2]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩|⟨q5,q9,j9⟩
     ·linarith only[t3,t4,t1,t7,w1,o7,re,ue,ezr,erz,hz.hw,q1,q3,q2,q9]
     ·linarith only[t3,t4,t1,t7,o7,re,ue,ezr,erz,hz.hw,q1,q3,q2,q9,j9]
  ·have fee73:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,o9,t1,t6,t7,w1,o7,ur,ezr,erz,q1,q3,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,o9,t1,t2,t6,w1,ezr,erz,az,q1,q3,q0,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t0,t5,w1,w0,o5,un,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t0,t5,t1,w1,w0,o5,un,ezr,erz,q1,q3,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t6,w1,re,ut,ez,erz,q1,q3,q6,j6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t0,t5,w1,w0,o5,un,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t0,t5,w1,w0,o5,un,ez,ezr,q1,q3,q0,j8,q9]
  ·have fee73:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,o9,t1,t6,t7,w1,o7,ur,ezr,erz,q1,q3,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,o9,t1,t2,t6,w1,ezr,erz,az,q1,q3,q0,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t0,t5,w1,w0,o5,un,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t0,t5,t1,w1,w0,o5,un,ezr,erz,q1,q3,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,t6,w1,re,ut,erz,q1,q3,q6,j6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t0,t5,w1,w0,o5,un,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t0,t5,w1,w0,o5,un,ez,ezr,q1,q3,q0,j8,q9]
  ·have fee73:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4⟩|⟨q0,j0,j4⟩|⟨q0,j0⟩
   ·linarith only[t3,t4,t5,w1,o8,ut,uv,uk,ez,kz,kwz,q1,q3,j4]
   ·linarith only[t3,t4,t5,o8,ut,uv,uk,ez,kz,kwz,q1,q3,j0,j4]
   ·linarith only[t3,t4,t5,w1,o8,ut,uv,uk,ez,kz,kwz,q3,q0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3,f7⟩|⟨q1,q3,f7⟩|⟨q1,q3⟩
  ·have fee73:=LocalBands73.low mix q1
   rcases hf with q0|q0
   ·rcases fee73 with ⟨q6,q2⟩
    ·rcases h.fix with q5|⟨q5,q9,j9⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q8|q8
      ·rcases step53 p (5069) with q7|q7
       ·rcases step53 w (-1286) with q4|q4
        ·exfalso;linarith only[t1,t2,t7,h.q.hK,o7,ie,q7,q4]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j1|j1
         ·exfalso;linarith only[t0,t1,t2,h.q.hK,q8,q4,j1]
         ·linarith only[t4,t0,t2,h.q.hK,w1,o7,ut,av,cm,hg,q3,q0,q2,q5,q8,j1]
       ·rcases step53 w (-1286) with q4|q4
        ·rcases step53 p (5073) with j1|j1
         ·exfalso;linarith only[t0,t1,t2,h.q.hK,uk,lf,q5,q8,q4,j1]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f5|f5
          ·linarith only[t4,t1,t2,h.q.hK,w1,ut,cm,hg,lf,q3,q0,q2,q5,q8,f5]
          ·linarith only[t4,t0,w1,ut,cm,hg,ie,lf,q3,q0,q2,q5,q8,q4,f5]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j1|j1
         ·exfalso;linarith only[t0,t1,t2,h.q.hK,q8,q4,j1]
         ·linarith only[t4,t0,h.q.hK,w1,ut,cm,hg,ie,q3,q0,q2,q5,q8,q7,j1]
      ·rcases h.bucket hg with q7|⟨q7,f1⟩|⟨q7,f1⟩|⟨q7,f1⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q4|q4
        ·linarith only[h.q.hc,t4,t2,h.q.hK,w1,ut,uv,ie,lf,q3,q2,q5,q8,q7,q4]
        ·linarith only[h.q.hc,t4,t5,h.q.hK,w1,o7,ut,uv,av,ie,q3,q2,q5,q8,q7,q4]
       ·linarith only[t4,t2,h.q.hK,w1,o7,ut,uv,av,ie,lf,q3,q0,q2,q5,q7,f1]
       ·linarith only[t4,t2,h.q.hK,w1,o7,ut,uv,av,ie,lf,q3,q0,q2,q5,q7,f1]
       ·linarith only[t4,t0,h.q.hK,w1,o7,ut,uv,av,ie,lf,q3,q0,q2,q5,q7,f1]
     ·linarith only[t4,t2,t7,h.q.hK,w1,o8,o7,uk,cm,hg,ie,q3,q0,q2,q9,j9]
   ·rcases fee73 with ⟨q6,q2⟩
    ·linarith only[t4,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,cm,hg,q1,q3,q0,q2]
  ·have fee73:=LocalBands73.one mix q1 (by decide)
   rcases hf with q0|q0
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,t5,w4,w6,w1,o8,um,ut,uv,cm,hg,ie,q1,q3,q0,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t5,w4,w6,w1,o8,um,ut,uv,ie,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t5,w4,w6,w1,o8,um,ut,uv,ie,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t5,w4,w6,w1,o8,um,ut,uv,ie,q1,q3,q0,q5,q9,f0]
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,cm,hg,q1,q3,q0,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q5,q9,f0]
  ·have fee73:=LocalBands73.middle mix q1 (by decide) hp
   rcases id hp with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[q1,q0]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·linarith only[t5,w4,w1,o8,um,ut,cm,hg,ie,ef,gr,her,q1,f7,j0,j6]
    ·exfalso;linarith only[q0,q6]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t4,t0,t5,w1,o7,ut,uv,av,cm,ie,gr,her,hw,f7,q0,q2]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t0,t5,w1,o7,ut,uv,av,cm,ie,gr,her,hw,q1,f7,j0]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t0,t5,w1,o7,ut,uv,av,cm,ie,gr,her,hw,q1,q3,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hs,hL,wax1,q0,q5,q9]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      linarith only[t3,o9,t5,w4,w6,w1,o8,ut,uv,hg,ie,hs,hL,wax1,q0,q8,j3]
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hs,wax1,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      linarith only[t3,o9,t5,w4,w6,w1,o8,ut,uv,hg,ie,hs,wax1,wax3,q0,q8,j5]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hs,wax1,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      linarith only[t3,o9,t5,w4,w6,w1,o8,ut,uv,ie,hs,j2,wax1,wax3,q0,q6,j5]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,o9,t5,h.q.hr,w1,o8,o5,un,av,uk,hs,rv,lmu,j2,wax2,q0,j9]
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,o9,t5,w1,o8,o5,ut,uk,ur,hs,rv,j2,wax0,wax2,j9]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q6|q6
    ·linarith only[o9,t5,t1,t7,w4,w6,w1,o8,o5,av,cm,hs,hL,lmu2,j2,y2,y,q0,q6]
    ·linarith only[o9,t5,t7,w4,w6,w1,o8,o5,av,ur,cm,ie,hs,lmu2,j2,y2,y,q0,q6]
   ·rcases nearDiv53 nuq2 with q6|⟨q6,q2⟩
    ·rcases nu with q5|q5
     ·linarith only[o9,t5,t1,t7,w4,w6,w1,o8,o5,av,cm,hs,lmu,j2,y2,y,q0,q6,q5]
     ·linarith only[o9,t5,w4,w6,w1,o8,ut,uv,cm,ie,hs,lmu2,j2,y2,y,q0,q6,q5]
    ·rcases nu with q5|q5
     ·linarith only[o9,t5,t7,w4,w6,w1,o8,o5,av,ur,cm,ie,hs,lmu,j2,y2,y,q2,q5]
     ·linarith only[o9,t5,w1,o8,o5,uk,ur,cm,ie,hs,rv,j2,y2,y,q0,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f4⟩|⟨j2,f4⟩|⟨j2,f4⟩
  ·have both73:=mainBands73 (by decide) (one j2) (mainY j2) (mainY j2)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·linarith only[t3,t1,w4,w6,w1,o8,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j4]
   ·rcases fee73 with ⟨q0,j0⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·rcases step53 k (69) with q5|q5
      ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,high.eq,wax0,q5]
      ·rcases step53 i (0) with q8|q8
       ·exfalso;linarith only[t0,t1,t7,w4,hg,la,high.eq,wax0,q6,q8]
       ·linarith only[t3,t4,t2,t7,w1,o8,ut,av,hg,ie,high.eq,wax0,wax1,j0,q5,q8]
     ·rcases h.uCases with q5|⟨q5,q9,j9,f2,g6⟩
      ·rcases h.highCash64 high with ⟨q8,j3⟩|q8|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exfalso;linarith only[q5,q8,q7]
        ·rcases step53 w (141) with q4|q4
         ·linarith only[t3,t4,o9,t5,w1,o8,ie,j2,wax0,wax1,j0,q6,q5,q7,q4]
         ·linarith only[t3,t4,o9,t1,w4,w6,w1,o8,ie,j2,wax0,wax1,j0,q5,q7,q4]
       ·linarith only[t3,t4,o9,t5,w1,o8,o5,ie,high.eq,j2,wax0,wax1,j0,q6,q5,q8]
       ·linarith only[t3,t4,o9,t5,w4,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax1,j0,q5,j3]
       ·exfalso;linarith only[t0,t1,t2,w4,w6,hg,hw,high.eq,wax0,f0]
      ·linarith only[t3,t4,o9,t5,w4,w6,w1,o8,um,uv,hg,high.eq,wax0,wax1,j0,q9,j9]
   ·rcases fee73 with ⟨q0,j0,j4,j7⟩
    ·linarith only[t3,o9,t5,t1,w4,w6,w1,o8,ut,av,hg,la,high.eq,wax0,wax1,wax3,j7]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·rcases step53 r (89) with q6|q6
     ·linarith only[t3,t4,t1,w4,w6,w1,o8,o5,un,av,hg,ie,high.eq,wax0,wax2,j4,q6]
     ·rcases h.uCases with q5|⟨q5,q9,j9,f2,g6⟩
      ·rcases h.vCases with q8|⟨q8,j3,f0,j5,g8,g9⟩
       ·rcases step53 a (0) with q7|q7
        ·linarith only[t3,t4,o9,t5,w1,o8,o5,high.eq,j2,wax0,wax2,j4,q6,q5,q8,q7]
        ·rcases step53 k (83) with q4|q4
         ·linarith only[t3,t4,t1,w4,w6,w1,o8,o5,hg,ie,high.eq,wax2,j4,q6,q5,q7,q4]
         ·linarith only[t3,t4,o9,t5,w1,o8,o5,hg,high.eq,wax0,wax2,j4,q5,q8,q7,q4]
       ·linarith only[t3,t4,t5,w4,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax2,j4,q5,q8,j3]
      ·linarith only[t3,t4,o9,t5,w4,w6,w1,o8,um,uv,hg,high.eq,wax0,wax2,j4,q9,j9]
   ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with q8|q8
       ·linarith only[t3,t7,w1,o7,av,ie,lm,high.eq,high.w2,j2,wax0,wax1,wax2,q2,j9,q8]
       ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
        ·rcases h.uCases with q4|⟨q4,f3,y4,y8,y9⟩
         ·rcases splitGap53 h.modT (by decide) (42) with j1|j1
          ·rcases step53 p (146) with f5|f5
           ·rcases step53 a (1) with g4|g4
            ·exfalso;linarith only[o9,t5,un,high.eq,j2,wax0,q2,q8,j1,f5,g4]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y1|y1
             ·exfalso;linarith only[ay,g4,y1]
             ·rcases step53 k (106) with y5|y5
              ·exfalso;linarith only[t1,un,ie,lm,high.eq,high.w5,j2,wax0,q2,j1,f5,y5]
              ·linarith only[t3,o9,t5,w1,high.eq,j2,wax0,wax1,wax2,q2,j9,q7,q4,j1,f5,y5]
           ·rcases step53 k (106) with g4|g4
            ·linarith only[t3,t1,w1,ie,high.eq,high.w5,j2,wax0,wax1,wax2,q2,j9,q8,q4,j1,g4]
            ·linarith only[t3,o9,t5,w1,high.eq,j2,wax0,wax1,wax2,q2,j9,q8,q7,q4,j1,g4]
          ·rcases step53 k (106) with f5|f5
           ·linarith only[t3,t1,w1,o7,ie,high.eq,high.w5,j2,wax0,wax1,wax2,q2,j9,q8,q4,f5]
           ·rcases step53 T (174) with g4|g4
            ·rcases splitGap53 h.modT (by decide) (43) with y1|y1
             ·linarith only[t3,o9,t5,w1,high.eq,j2,wax0,wax1,wax2,q2,j9,q8,q7,q4,f5,y1]
             ·exfalso;linarith only[un,g4,y1]
            ·rcases splitGap53 h.modT (by decide) (43) with y1|y1
             ·exfalso;linarith only[q4,g4,y1]
             ·linarith only[t3,o9,t5,w1,o7,high.eq,j2,wax0,wax1,wax2,j9,q8,q7,q4,f5,y1]
         ·rcases splitGap53 h.q.hp (by decide) (43) with j1|j1
          ·rcases step53 T (180) with f5|f5
           ·linarith only[t3,w1,um,ie,lm,high.eq,j2,wax0,wax1,wax2,q2,j9,q7,y4,j1,f5]
           ·rcases step53 r (86) with g4|g4
            ·exfalso;linarith only[t1,hg,ie,lm,q8,y4,g4]
            ·linarith only[t3,w1,o7,um,lm,high.eq,j2,wax0,wax1,wax2,q2,j9,q7,j1,f5,g4]
          ·linarith only[t3,o9,t5,w1,o7,um,high.eq,high.w5,j2,wax0,wax1,wax2,q2,j9,q7,j1]
        ·exfalso;linarith only[q0,y0]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
      ·rcases step53 p (373) with q8|q8
       ·exfalso;linarith only[t0,t1,t2,high.eq,j2,wax0,j0,j7,q5,q8]
       ·linarith only[t3,t7,w1,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,q0,j4,j6,q5,q8]
      ·rcases h.vCases with q8|⟨q8,j3,f0,j5,g8,g9⟩
       ·rcases step53 p (399) with q7|q7
        ·linarith only[t3,w1,ut,ie,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6,q5,q8,q7]
        ·linarith only[t3,o9,t5,w1,ut,high.eq,j2,wax0,wax1,wax2,q0,j0,j6,q5,q8,q7]
       ·linarith only[t3,t5,w1,o5,ie,high.eq,j2,wax0,wax1,wax2,j7,j6,q5,q8,j3,g9]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with q8|q8
       ·exfalso;linarith only[t0,t7,hg,lm,j0,q5,q8]
       ·linarith only[t3,t5,w1,ut,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6,q5,q8]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q5,q9]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,o9,t5,w1,o7,av,ie,lm,high.eq,high.w2,j2,wax0,y7,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t5,t1,w1,ut,high.eq,high.w2,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t5,w1,ut,ie,lm,high.w2,high.w5,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
    ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,o9,t5,w1,o7,av,ie,lm,high.eq,high.w2,j2,wax1,ge8,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t5,t1,w1,ut,high.eq,high.w2,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t5,w1,ut,ie,lm,high.w2,high.w5,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j2 with q0|⟨q0,j0⟩|q0
   ·linarith only[t4,o9,t5,t1,w4,w6,w1,o8,ut,av,la,high.eq,j2,f4,y,y2,q0]
   ·linarith only[o9,t5,t1,w4,w6,w1,o8,ut,av,la,high.eq,j2,f4,y,y2,q0,j0]
   ·rcases h.mains60 high with ⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8,g5⟩|⟨q6,q2,j6,j8,g5⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·linarith only[t4,o9,t5,w1,o7,av,ie,lm,high.eq,high.w2,j2,f4,y,y2,q0,q9]
    ·linarith only[t4,o9,t5,t1,w1,ut,high.eq,high.w2,j2,f4,y,y2,q0,q6,q2,j8]
    ·linarith only[t4,t5,w1,ut,ie,lm,high.w2,high.w5,j2,f4,y,y2,q0,q6,q2,j8]
    ·linarith only[t4,o9,t1,w1,ut,ie,lm,high.eq,j2,f4,y,y2,q0,q6,q2,j8]
    ·linarith only[t4,o9,t1,w1,ut,ie,lm,high.eq,j2,f4,y,y2,q0,q6,q2,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j2 with q0|⟨q0,j0,j4⟩|q0
   ·linarith only[t4,o9,t5,t1,w4,w6,w1,o8,ut,av,la,high.eq,j2,f4,y,y2,q0]
   ·linarith only[o9,t5,w4,w6,w1,o8,ut,av,lm,high.eq,high.w2,j2,f4,y,y2,q0,j0]
   ·linarith only[t4,o9,w1,o5,o7,ut,av,ie,lm,high.eq,high.w2,j2,f4,y,y2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[t4,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,high.eq,high.w2,j2,f4,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x158
section ProofsLocalPay71PriceProofG12863x149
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
theorem pay71PriceProofG12863x149:MixRules62 .psi 128 ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have w0:=h.limit;have w1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q3,f7,g7⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩
  ·have fee73:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩
   ·linarith only[t3,t5,t6,w1,o8,o5,un,ue,ezr,erz,q1,q3,g7,j7]
   ·linarith only[t3,t5,t6,o8,o5,un,ue,ezr,erz,q1,q3,g7,j7,f6]
  ·have fee73:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q0,j0⟩|⟨q0,j0,j4⟩
   ·rcases h.noGPay with q6|⟨q6,q2⟩|q6
    ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q6]
    ·linarith only[t3,t4,o9,t1,t2,t6,w1,o7,av,ezr,erz,q1,q3,j0,q2]
    ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩|⟨q5,q9,j9,f2⟩
     ·linarith only[t3,t4,o9,t1,t2,w1,av,ezr,erz,az,q1,q3,j0,q6,q9]
     ·linarith only[t3,t4,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,j0,q6,q9]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,j3⟩|q8|q8|q8
      ·exfalso;linarith only[q5,q8]
      ·exfalso;linarith only[q9,q8]
      ·linarith only[t3,t4,o9,t1,t6,w1,ut,erz,q1,q3,j0,q5,j9,f2,q8]
      ·linarith only[t3,t4,o9,t1,t2,w1,w0,o7,ut,erz,q1,q3,j0,q5,q8]
      ·linarith only[t3,t4,o9,t6,w1,w0,o5,un,ez,ezr,q1,q3,j0,q8,j3]
      ·linarith only[t3,t4,o9,t1,t6,w1,ut,ez,erz,q1,q3,j0,q5,j9,q8]
      ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,j0,q5,q8]
      ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q8]
     ·rcases h.zero67 with q8|q8|q8|⟨q8,j3⟩|q8|q8|q8
      ·exfalso;linarith only[q5,q8]
      ·exfalso;linarith only[q9,q8]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,ut,erz,q1,q3,j0,q5,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t6,w1,w0,ut,ez,erz,q1,q3,j0,q5,q7,f1]
       ·linarith only[t3,t4,o9,t6,w1,ut,ez,ezr,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,j0,q5,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,j0,q5,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,j3,q7]
       ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t2,t6,w1,w0,o5,un,ezr,q1,q3,j0,q7,f1]
       ·linarith only[t3,t4,o9,t2,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,q7]
       ·linarith only[t3,t4,o9,t2,t6,w1,w0,o5,ut,ezr,hz.hw,q1,q3,j0,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q7]
      ·linarith only[t3,t4,o9,t2,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,q8]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t2,t6,w1,w0,o5,un,ezr,q1,q3,j0,q7,f1]
       ·linarith only[t3,t4,o9,t2,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,q7]
       ·linarith only[t3,t4,o9,t2,t6,w1,w0,o5,ut,ezr,hz.hw,q1,q3,j0,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,j0,q5,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,f1]
       ·linarith only[t3,t4,o9,t2,t6,w1,ut,ezr,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q7]
     ·linarith only[t3,t4,t1,t2,w1,o5,ut,ezr,erz,hz.hw,q1,q3,j0,j9,f2]
     ·rcases h.zero67 with q8|q8|q8|⟨q8,j3⟩|q8|q8|q8
      ·exfalso;linarith only[q5,q8]
      ·exfalso;linarith only[q9,q8]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,ut,erz,q1,q3,j0,q5,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,ut,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,j0,q5,f1]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,ut,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,j3,q7]
       ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,j0,q5,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,f1]
       ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
      ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q8]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,ut,erz,q1,q3,j0,q5,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,un,ezr,q1,q3,j0,q7,f1]
       ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,ut,erz,q1,q3,j0,q5,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,un,ezr,q1,q3,j0,q7,f1]
       ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
     ·rcases h.zero67 with q8|q8|q8|⟨q8,j3⟩|q8|q8|q8
      ·exfalso;linarith only[q5,q8]
      ·exfalso;linarith only[q9,q8]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,ut,erz,q1,q3,j0,q5,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,j0,q5,f1]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,ut,erz,q1,q3,j0,q5,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q7]
       ·linarith only[t3,t4,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,j0,q5,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,j3,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,ut,erz,q1,q3,j0,q5,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,f1]
       ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
      ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q8]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,j0,q5,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,un,ezr,q1,q3,j0,q7,f1]
       ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q5,q7]
       ·exfalso;linarith only[q9,q7]
       ·linarith only[t3,t4,o9,t6,w1,o5,un,ezr,hz.hw,q1,q3,j0,f2,q8,q7]
       ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,j0,q5,q8,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,un,ezr,q1,q3,j0,q7,f1]
       ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j0,f2,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
       ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,j0,q7]
   ·rcases h.noGPay with q6|⟨q6,q2⟩|q6
    ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q6]
    ·linarith only[t3,t4,o9,t1,t2,t6,o7,av,ezr,erz,q1,q3,j0,j4,q2]
    ·linarith only[t3,t4,o9,t1,t2,o5,ut,av,erz,az,q1,q3,j0,j4,q6]
  ·have fee73:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,o9,t1,h.q.ha,w1,av,erz,az,q1,q3,q0,j0,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,o9,t1,h.q.ha,w1,av,erz,az,q1,q3,q6,q2,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,w1,w0,o5,un,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,w1,o5,ut,ezr,erz,hz.hw,q1,q3,j6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·rcases h.zero67 with q8|q8|q8|⟨q8,j3⟩|q8|q8|q8
      ·exfalso;linarith only[q6,q8]
      ·exfalso;linarith only[q2,q8]
      ·linarith only[t3,t4,o9,t1,t2,w1,w0,ut,erz,q1,q3,q6,j8,q9,q8]
      ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,q9,j3]
      ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j8,q9,q8]
      ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,q9,q8]
      ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,q9,q8]
    ·rcases fee73 with ⟨q5,q9⟩
     ·rcases h.zero67 with q8|q8|q8|⟨q8,j3⟩|q8|q8|q8
      ·exfalso;linarith only[q6,q8]
      ·exfalso;linarith only[q2,q8]
      ·linarith only[t3,t4,o9,t1,t2,w1,w0,ut,erz,q1,q3,q6,j8,q9,q8]
      ·linarith only[t3,t4,o9,t2,t6,w1,w0,o5,un,ezr,q1,q3,q9,q8,j3]
      ·linarith only[t3,t4,o9,t1,t2,w1,o5,ut,ezr,erz,q1,q3,j8,q9,q8]
      ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,q9,q8]
      ·linarith only[t3,t4,o9,t1,t2,w1,w0,o5,ut,ezr,erz,q1,q3,q9,q8]
  ·have fee73:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,o9,t1,h.q.ha,w1,av,erz,az,q1,q3,q0,j0,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,o9,t1,h.q.ha,w1,av,erz,az,q1,q3,q6,q2,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,w1,w0,o5,un,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,w1,o5,ut,ezr,erz,hz.hw,q1,q3,j6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,j8,q9]
  ·have fee73:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4⟩|⟨q0,j0,j4⟩|⟨q0,j0⟩
   ·linarith only[t3,t4,t5,w1,o8,o5,ut,uv,ez,kz,kwz,q1,q3,j4]
   ·linarith only[t3,t4,t5,o8,o5,ut,uv,ez,kz,kwz,q1,q3,j0,j4]
   ·linarith only[t3,t4,t5,w1,o8,o5,ut,uv,ez,kz,kwz,q3,q0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3,f7⟩|⟨q1,q3,f7⟩|⟨q1,q3⟩
  ·have fee73:=LocalBands73.low mix q1
   rcases hf with q0|q0
   ·rcases fee73 with ⟨q6,q2⟩
    ·rcases step53 p (5069) with q5|q5
     ·rcases step53 w (-1286) with q8|q8
      ·exfalso;linarith only[t1,t2,t7,h.q.hK,o7,ie,q5,q8]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q7|q7
       ·linarith only[t4,t0,t1,t7,w1,o5,o7,un,uk,cm,ie,q3,q0,q2,q8,q7]
       ·linarith only[t4,t0,t1,t7,w1,o5,o7,ut,uk,cm,hg,ie,q3,q0,q2,q7]
     ·rcases h.uCases with q8|⟨q8,j3,f0,j5,g8⟩
      ·rcases h.bucket hg with q7|⟨q7,f1⟩|⟨q7,f1⟩|⟨q7,f1⟩
       ·rcases step53 w (-1286) with q4|q4
        ·rcases step53 p (5073) with j1|j1
         ·rcases h.fix with f5|⟨f5,o1,o0⟩
          ·rcases splitMultiple53 hb0 (by decide) (-49) with g4|g4
           ·linarith only[t3,t4,t0,t1,t7,h.q.hK,w1,o5,o7,ie,q3,q2,q8,q7,j1,g4]
           ·exfalso;linarith only[t1,t2,lf,q8,q4,j1,f5,g4]
          ·linarith only[t3,t4,t1,t2,t7,h.q.hK,w1,o7,hg,ie,q3,q0,q2,q8,q4,o0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f5|f5
          ·linarith only[t3,t4,t0,t1,t7,h.q.hK,w1,o5,o7,ie,lf,q3,q2,q8,q7,f5]
          ·linarith only[t3,t4,t0,t1,w1,o5,hg,ie,lf,q3,q0,q2,q8,q4,f5]
        ·rcases h.vCases with j1|⟨j1,f8,y3,o2,o3,o4⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f5|f5
          ·linarith only[t3,t4,t7,h.q.hK,w1,o5,o7,ie,q3,q2,q5,q8,q7,q4,j1,f5]
          ·linarith only[t3,t4,t7,h.q.hK,w1,o5,o7,hg,ie,q3,q0,q2,q5,q8,j1,f5]
         ·linarith only[t3,t4,t2,w1,o5,o7,uk,hg,ie,lf,q3,q0,q2,q8,j1,f8]
       ·linarith only[t4,t1,t2,t7,h.q.hK,w1,o5,o7,ie,lf,q3,q0,q2,q8,q7,f1]
       ·linarith only[t4,t1,t2,t7,h.q.hK,w1,o5,o7,ie,lf,q3,q0,q2,q8,q7,f1]
       ·linarith only[t4,t0,t1,t7,h.q.hK,w1,o5,o7,ie,lf,q3,q0,q2,q8,q7,f1]
      ·linarith only[t4,t1,t2,w1,o7,um,uk,cm,hg,ie,lf,q3,q0,q2,j3,f0]
   ·rcases fee73 with ⟨q6,q2⟩
    ·linarith only[t4,o9,t5,t7,w4,w6,w1,o8,o5,av,cm,hg,ie,q1,q3,q0,q2]
  ·have fee73:=LocalBands73.one mix q1 (by decide)
   rcases hf with q0|q0
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,t5,t2,w4,w6,w1,o8,ut,uv,cm,hg,ie,q1,q3,q0,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t5,t2,w4,w6,w1,o8,ut,uv,ie,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t5,t2,w4,w6,w1,o8,ut,uv,ie,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t5,t2,w4,w6,w1,o8,ut,uv,ie,q1,q3,q0,q5,q9,f0]
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,o9,t5,t7,w4,w6,w1,o8,o5,un,av,cm,hg,q1,q3,q0,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,o9,t5,t7,w4,w6,w1,o8,o5,un,av,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,o9,t5,t7,w4,w6,w1,o8,o5,un,av,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,o9,t5,t7,w4,w6,w1,o8,o5,un,av,q1,q3,q0,q5,q9,f0]
  ·have fee73:=LocalBands73.middle mix q1 (by decide) hp
   rcases id hp with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[q1,q0]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·linarith only[t5,t2,w4,w6,w1,o8,ut,uv,cm,ie,gr,her,q1,f7,j0,j6]
    ·exfalso;linarith only[q0,q6]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t4,t5,t2,w1,o5,o7,ut,av,cm,ie,gr,her,hw,f7,q0,q2]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t5,t2,w1,o5,o7,ut,av,cm,ie,gr,her,hw,q1,f7,j0]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t5,t2,w1,o5,o7,ut,av,cm,ie,gr,her,hw,q1,q3,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t3:=h.q.hc;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9⟩:=mixCell
     linarith only[t3,o9,t5,t7,w1,o8,o5,un,av,hg,hk,hs,hL,wax1,q0,q5,q9]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      linarith only[t3,t5,h.q.hv.2,w1,o8,ut,uv,hg,ie,hk,hs,hL,wax1,q0,q8,j3]
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,o9,t5,t7,w1,o8,o5,un,av,hg,hk,hs,wax1,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      linarith only[t3,t5,h.q.hv.2,w1,o8,ut,uv,hg,ie,hk,hs,wax1,wax3,q0,q8,j5]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,o9,t5,t7,w1,o8,o5,un,av,hg,hk,hs,wax1,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      linarith only[t3,t5,h.q.hv.2,w1,o8,ut,uv,ie,hk,hs,j2,wax1,wax3,q0,q6,j5]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,o9,t5,h.q.hr,w1,o8,o5,av,ur,hk,hs,rv,lmu,j2,wax2,q0,j9]
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,o9,t5,w1,o8,o5,ut,ur,hk,hs,rv,j2,wax0,wax2,j9]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q6|q6
    ·linarith only[o9,t5,t7,w1,o8,o5,un,av,cm,hk,hs,hL,lmu2,j2,y2,y,q0,q6]
    ·linarith only[o9,t5,h.q.hr,w1,o8,o5,un,av,cm,hk,hs,rv,lmu2,j2,y2,y,q0,q6]
   ·rcases nearDiv53 nuq2 with q6|⟨q6,q2⟩
    ·rcases nu with q5|q5
     ·linarith only[h.q.he.2,t5,w1,o8,o5,un,av,cm,ie,hk,hs,lmu,j2,y2,y,q0,q6,q5]
     ·linarith only[t5,w1,o8,o5,ut,uv,cm,ie,hk,hs,lmu2,j2,y2,y,q0,q6,q5]
    ·rcases nu with q5|q5
     ·linarith only[o9,t5,t7,w1,o8,o5,un,av,cm,hk,hs,rv,lmu,j2,y2,y,q0,q5]
     ·linarith only[o9,t5,h.q.hr,w1,o8,ut,ur,cm,hk,hs,rv,j2,y2,y,q0,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f4⟩|⟨j2,f4⟩|⟨j2,f4⟩
  ·have both73:=mainBands73 (by decide) (one j2) (mainY j2) (mainY j2)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·linarith only[t3,t1,t7,w4,w6,w1,o8,o5,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j4]
   ·rcases fee73 with ⟨q0,j0⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·rcases step53 k (69) with q5|q5
      ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,high.eq,wax0,q5]
      ·rcases step53 i (0) with q8|q8
       ·exfalso;linarith only[t0,t1,t7,w4,hg,la,high.eq,wax0,q6,q8]
       ·linarith only[t3,t4,t2,t7,w1,o8,ut,av,hg,ie,high.eq,wax0,wax1,j0,q5,q8]
     ·rcases h.uCases with q5|⟨q5,q9,j9,f2,g6⟩
      ·rcases h.highCash64 high with ⟨q8,j3⟩|q8|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩
       ·linarith only[t3,t4,o9,t5,w4,w6,w1,o8,ie,j2,wax0,wax1,j0,q6,q5,q8]
       ·linarith only[t3,t4,o9,t5,w1,o8,o5,ie,high.eq,j2,wax0,wax1,j0,q6,q5,q8]
       ·linarith only[t3,t4,t0,t5,w4,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax1,j0,q5,j3]
       ·exfalso;linarith only[t0,t1,t2,w4,w6,hg,hw,high.eq,wax0,f0]
      ·linarith only[t3,t4,o9,t5,w4,w6,w1,o8,um,uv,hg,high.eq,wax0,wax1,j0,q9,j9]
   ·rcases fee73 with ⟨q0,j0,j4,j7⟩
    ·linarith only[t3,o9,t5,t7,w4,w6,w1,o8,o5,un,av,hg,high.eq,wax0,wax1,wax3,j7]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·rcases step53 r (89) with q6|q6
     ·linarith only[t3,t4,t1,w4,w6,w1,o8,o5,un,av,hg,ie,high.eq,wax0,wax2,j4,q6]
     ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
      ·rcases h.uCases with q8|⟨q8,j3,f0,j5,g8⟩
       ·rcases step53 a (0) with q7|q7
        ·linarith only[t3,t4,o9,t5,w1,o8,o5,high.eq,j2,wax0,wax2,j4,q6,q5,q8,q7]
        ·linarith only[t3,t4,o9,t5,w4,w6,w1,o8,o5,hg,high.eq,wax0,wax2,j4,q5,q8,q7]
       ·linarith only[t3,t4,o9,t5,w4,w6,w1,o8,um,hg,high.eq,wax0,wax2,j4,q5,j3,f0]
      ·linarith only[t3,t4,t5,w4,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax2,j4,q5,q9,g2]
   ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·linarith only[t3,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax0,wax1,wax2,q0,q2,j9]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·rcases step53 p (373) with q5|q5
      ·linarith only[t3,t1,t2,w1,ut,ie,high.eq,j2,wax0,wax1,wax2,q0,j4,j7,j6,q5]
      ·rcases step53 e (0) with q8|q8
       ·rcases splitGap53 h.q.hp (by decide) (42) with q7|q7
        ·exfalso;linarith only[t7,hg,high.eq,j0,q8,q7]
        ·linarith only[t3,t5,w1,ut,ie,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6,q8,q7]
       ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
        ·rcases step53 k (106) with q4|q4
         ·linarith only[t3,t7,w1,ut,lm,high.eq,j2,wax0,wax1,wax2,q0,j6,q5,q8,q7,q4]
         ·linarith only[t3,t7,w1,ut,high.eq,j2,wax0,wax1,wax2,q0,j4,j7,j6,q8,q7,q4]
        ·linarith only[t3,t0,w1,o5,ie,high.eq,high.w2,j2,wax0,wax1,wax2,j7,j6,q7,f1,g0]
    ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·linarith only[t3,t0,w1,ut,lm,high.eq,high.w5,j2,wax0,wax1,wax2,q0,j0,j7,q6,j9]
     ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax0,y7,q0,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t1,w1,ut,ie,high.eq,high.w2,j2,wax0,y7,q0,j0,j4,j7,q2]
     ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t0,w1,ut,lm,high.eq,high.w5,j2,wax0,y7,q0,j0,j7,q6,q9]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
    ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax1,ge8,q0,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t1,w1,ut,ie,high.eq,high.w2,j2,wax1,ge8,q0,j0,j4,j7,q2]
     ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t0,w1,ut,lm,high.eq,high.w5,j2,wax1,ge8,q0,j0,j7,q6,q9]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,o9,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j2 with q0|⟨q0,j0⟩|q0
   ·linarith only[t4,o9,t5,t7,w4,w6,w1,o8,o5,un,av,high.eq,j2,f4,y,y2,q0]
   ·linarith only[o9,t5,t7,w4,w6,w1,o8,o5,un,av,high.eq,j2,f4,y,y2,q0,j0]
   ·rcases h.mains60 high with ⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8,g5⟩|⟨q6,q2,j6,j8,g5⟩
    ·linarith only[t4,t0,t1,w1,o7,un,av,ie,lm,high.eq,j2,f4,y,y2,q0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q5|q5
     ·exfalso;linarith only[t0,t1,t2,t7,lm,j2,q5]
     ·rcases step53 r (170) with q8|q8
      ·exfalso;linarith only[t7,high.eq,j2,q2,q5,q8]
      ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
       ·linarith only[t4,t5,w1,ut,lm,high.eq,j2,f4,y,y2,q0,q6,q2,j8,q8,q7]
       ·linarith only[t4,t2,w1,o5,ie,high.eq,high.w2,j2,f4,y,y2,q0,j8,q7,f1,g0]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·linarith only[t4,t0,w1,ut,lm,high.eq,high.w5,j2,f4,y,y2,q0,q6,q2,j8,q5]
     ·exfalso;linarith only[t0,t5,high.w2,j6,q5,q9]
    ·linarith only[t4,o9,t1,w1,ut,ie,lm,high.eq,j2,f4,y,y2,q0,q6,q2,j8]
    ·linarith only[t4,o9,t1,w1,ut,ie,lm,high.eq,j2,f4,y,y2,q0,q6,q2,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j2 with q0|⟨q0,j0,j4⟩|q0
   ·linarith only[t4,o9,t5,t7,w4,w6,w1,o8,o5,un,av,high.eq,j2,f4,y,y2,q0]
   ·linarith only[o9,t5,w1,o8,o5,un,av,lm,high.eq,high.w2,j2,f4,y,y2,q0,j0]
   ·linarith only[t4,t1,t2,w1,o5,o7,ut,av,ie,lm,high.w2,j2,f4,y,y2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[t4,o9,t5,t1,w1,o8,o5,o7,ut,av,high.eq,high.w2,j2,f4,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG12863x149
section ProofsLocalPay72PriceProofG12863x355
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
theorem pay72PriceProofG12863x355:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ 514326852:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t8:=h.q.hX;have w0:=h.limit;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q3,f7,g7⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩
  ·have fee73:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩
   ·linarith only[t3,t5,w4,w6,w1,o8,o5,un,ue,ezr,kwz,q1,q3,f7,g7,j7]
   ·linarith only[t3,t5,w4,w6,o8,o5,un,ue,ezr,kwz,q1,q3,f7,g7,j7,f6]
  ·have fee73:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.fix with q0|⟨q0,j0,j4⟩
   ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j6⟩
    ·rcases h.noGPay with q5|⟨q5,q9⟩|q5
     ·exfalso;linarith only[o9,t1,t2,w4,w6,az,hz.hw,q1,q5]
     ·exfalso;linarith only[q0,q5]
     ·rcases h.zeros60 with ⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q2,q5,j3]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,f0,j5,q7]
       ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,o7,ut,erz,q1,q3,q0,q2,q7]
       ·linarith only[t3,t4,t8,o9,t2,t6,w1,w0,o5,un,ezr,q1,q3,q2,q7,f1]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,f0,q7]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q7]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q7]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t2,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,q7,f1,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t2,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,t8,o9,t2,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,o5,ut,ezr,erz,q1,q3,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t2,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t2,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w1,ut,ez,erz,q1,q3,q0,q2,f0,j5]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,w1,w0,ut,ez,erz,hz.hw,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,f1,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,o5,ut,ezr,erz,q1,q3,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,w1,w0,ut,ez,erz,hz.hw,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,w0,o5,un,ez,ezr,q1,q3,q2,q4,f3]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,f1,q4]
        ·linarith only[t3,t4,t8,o9,w1,w0,ut,ez,erz,hz.hw,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,o5,ut,ezr,erz,q1,q3,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
    ·rcases h.noGPay with q5|⟨q5,q9⟩|q5
     ·exfalso;linarith only[o9,t1,t2,w4,w6,az,hz.hw,q1,q5]
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t3,t4,t8,o9,t1,t2,h.q.ha,ut,erz,az,q1,q3,q0,q2,j6,q5]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩|⟨q5,q9,j9⟩
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,h.q.ha,w1,o7,ezr,erz,q1,q3,q2,q9]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,h.q.ha,o7,ezr,erz,q1,q3,q2,q9,j9]
  ·have fee73:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,w4,w6,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,o7,av,ezr,erz,q1,q3,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,o9,t1,t2,w1,av,ezr,erz,az,q1,q3,q0,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,un,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,t6,w1,ut,ez,erz,q1,q3,q6,j6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,j8,q9]
  ·have fee73:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,w4,w6,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,o7,av,ezr,erz,q1,q3,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,o9,t1,t2,w1,av,ezr,erz,az,q1,q3,q0,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,un,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,t6,w1,ut,ez,erz,q1,q3,q6,j6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,j8,q9]
  ·have fee73:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4⟩|⟨q0,j0,j4⟩|⟨q0,j0⟩
   ·rcases h.fix with q6|⟨q6,q2,j6⟩
    ·rcases h.neg hz with q5|⟨q5,q9⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
      ·exfalso;linarith only[t1,ez,kwz,q1,q8]
      ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
       ·linarith only[t3,t4,t5,w4,w6,w1,o8,ut,kwz,q3,q0,j0,j4,q6,q8,q7]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[t3,t4,t5,w1,o8,o5,q1,q3,j0,j4,q5,q7,g1,g0,ve]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
      ·exfalso;linarith only[t0,t1,q1,q9,q8]
      ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
       ·linarith only[t3,t4,t5,w1,o8,ut,kwz,q3,q0,j0,j4,q6,q5,q8,q7]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        rcases splitGap53 h.q.hp (by decide) (16) with q4|q4
        ·exfalso;linarith only[q1,q9,q7,ve,q4]
        ·linarith only[t3,t4,o9,t5,w1,o8,o5,q3,q0,j0,j4,q5,q7,g0,q4]
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases h.uCases with q8|⟨q8,j3,f0,j5,g8⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q7|q7
       ·exfalso;linarith only[t1,ez,kwz,q1,q7]
       ·linarith only[t3,t4,t5,w4,w6,w1,o8,kwz,q3,q0,j0,j4,q6,q2,q8,q7]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q7|q7
       ·exfalso;linarith only[t1,ez,kwz,q1,q7]
       ·rcases step53 T (10) with q4|q4
        ·linarith only[t3,t4,t0,t5,w1,o8,uk,q1,q3,j0,j4,q2,q9,q8,f0,q4]
        ·rcases h.neg hz with j1|⟨j1,f8⟩
         ·rcases splitGap53 h.modT (by decide) (2) with f5|f5
          ·exfalso;linarith only[um,q4,f5]
          ·linarith only[t3,t4,t0,t5,w1,o8,uk,q1,q3,j0,j4,q2,q8,j1,f5]
         ·linarith only[t3,t4,o9,t5,w1,o8,um,q3,q0,j0,j4,q2,q9,f0,q7,j1]
   ·linarith only[t3,t4,t8,t0,t5,o8,ut,uv,uk,ez,kwz,q1,q3,j0,j4]
   ·linarith only[t3,t4,t8,t0,t5,w1,o8,ut,uv,uk,ez,kwz,q3,q0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3,f7⟩|⟨q1,q3,f7⟩|⟨q1,q3⟩
  ·have fee73:=LocalBands73.low mix q1
   rcases h.fix with q0|⟨q0,j0,j4⟩
   ·rcases hf with q6|q6
    ·rcases fee73 with ⟨q5,q9⟩
     ·rcases step53 p (5069) with q8|q8
      ·rcases step53 w (-1286) with q7|q7
       ·exfalso;linarith only[t1,t2,t7,h.q.hK,o7,ie,q8,q7]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q4|q4
        ·linarith only[t4,t8,t0,t1,t2,t7,h.q.hK,w1,o7,ut,cm,q3,q0,q6,q9,q7,q4]
        ·linarith only[t4,t8,t0,t1,t2,t7,h.q.hK,w1,o7,ut,cm,hg,q3,q0,q6,q9,q4]
      ·rcases step53 w (-1286) with q7|q7
       ·rcases h.bucket hg with q4|⟨q4,f3⟩|⟨q4,f3⟩|⟨q4,f3⟩
        ·rcases step53 p (5073) with j1|j1
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f5|f5
          ·linarith only[h.q.hc,t4,t8,t0,t1,t2,t7,h.q.hK,w1,o7,ut,q3,q0,q9,q4,j1,f5]
          ·exfalso;linarith only[t1,t2,ut,lf,q0,q7,j1,f5]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f5|f5
          ·linarith only[h.q.hc,t4,t8,t0,t1,t2,t7,h.q.hK,w1,o7,ut,lf,q3,q0,q9,q4,f5]
          ·linarith only[h.q.hc,t4,t8,t0,t1,t2,w1,ut,hg,lf,q3,q0,q6,q9,q7,f5]
        ·linarith only[t4,t8,t0,t1,t2,t7,h.q.hK,w1,o7,ut,lf,q3,q0,q6,q9,q4,f3]
        ·linarith only[t4,t8,t0,t1,t2,t7,h.q.hK,w1,o7,ut,lf,q3,q0,q6,q9,q4,f3]
        ·linarith only[t4,t8,t0,t1,t2,t7,h.q.hK,w1,o7,ut,lf,q3,q0,q6,q9,q4,f3]
       ·rcases h.vCases with q4|⟨q4,f3,y4,y8,y9,y6⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j1|j1
         ·linarith only[t4,t8,t0,t7,h.q.hK,w1,o7,ut,cm,q3,q0,q6,q9,q8,q7,q4,j1]
         ·linarith only[t4,t8,t0,t7,h.q.hK,w1,o7,ut,cm,hg,q3,q0,q6,q9,q8,q4,j1]
        ·linarith only[t4,t8,t0,t2,w1,o7,uk,cm,hg,lf,q3,q0,q6,q9,q4,f3,y6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t4,t8,t0,t5,t7,w4,w6,w1,o8,o5,un,av,cm,hg,q1,q3,q6,q9]
   ·rcases hf with q6|q6
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t4,t8,t0,t2,w1,o8,o7,um,av,uk,cm,hg,q3,j0,j4,q6,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t4,t8,t0,t5,t7,w4,w6,w1,o8,av,cm,hg,q1,q3,q0,j0,q6,q9]
  ·have fee73:=LocalBands73.one mix q1 (by decide)
   rcases hf with q0|q0
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,t0,t5,t2,w4,w6,w1,o8,o5,uv,cm,hg,q1,q3,q0,q6,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t0,t5,t2,w4,w6,w1,o8,o5,uv,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t0,t5,t2,w4,w6,w1,o8,o5,uv,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t0,t5,t2,w4,w6,w1,o8,o5,uv,q1,q3,q0,q5,q9,f0]
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,t0,t5,t7,w4,w6,w1,o8,o5,un,av,cm,hg,q1,q3,q0,q6,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t0,t5,t7,w4,w6,w1,o8,o5,un,av,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t0,t5,t7,w4,w6,w1,o8,o5,un,av,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t0,t5,t7,w4,w6,w1,o8,o5,un,av,q1,q3,q0,q5,q9,f0]
  ·have fee73:=LocalBands73.middle mix q1 (by decide) hp
   rcases id hp with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[q1,q0]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·rcases hf with q5|q5
     ·linarith only[t8,t0,t5,t2,w4,w6,w1,o8,o5,uv,cm,hg,q1,f7,j0,j6,q5]
     ·rcases h.vCases with q8|⟨q8,j3,f0,j5,g8,g9⟩
      ·linarith only[t8,t0,t5,w4,w1,o8,ut,av,cm,hg,ef,her,q1,f7,j0,j6,q5,q8]
      ·rcases step53 r (129) with q7|q7
       ·exfalso;linarith only[hg,q0,q5,j3,j5,q7]
       ·linarith only[t8,t0,t5,w4,w6,w1,o8,o5,cm,q1,f7,j0,j6,q5,q8,j3,g9,q7]
    ·exfalso;linarith only[q0,q6]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t4,t8,t0,t5,t2,w1,o5,o7,uv,av,cm,gr,her,hw,f7,q0,q2]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t8,t0,t5,t2,w1,o5,o7,uv,av,cm,gr,her,hw,q1,f7,j0]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t8,t0,t5,t2,w1,o5,o7,uv,av,cm,gr,her,hw,q1,q3,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t0:=h.q.he.2;have t3:=h.q.hc;have t5:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9⟩:=mixCell
     linarith only[t3,t0,t5,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hk,hL,hX,wax1,q0,q5,q9]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      linarith only[t3,t0,t5,w4,w6,w1,o8,o5,un,uv,hg,hk,hL,hX,wax1,q0,q8,j3]
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,t0,t5,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hk,wax1,wax2,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      linarith only[t3,t0,t5,w4,w6,w1,o8,o5,un,uv,hg,hk,wax1,wax2,wax3,q0,q8,j5]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,t0,t5,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hk,wax1,wax2,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      linarith only[t3,t0,t5,w4,w6,w1,o8,o5,un,uv,hk,j2,wax1,wax2,wax3,q0,q6,j5]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,t0,t5,w4,w6,w1,o8,o5,un,av,ue,hg,hk,rv,lmu,xmu,wax2,q0,j9]
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     rcases h.vCases with q8|⟨q8,j3,f0,j5,g8,g9⟩
     ·linarith only[t3,t5,h.q.hr,h.q.hK,w1,o8,o5,ur,ue,hk,j2,wax0,wax1,wax2,j9,q8]
     ·have vr:=hv q8
      rcases nearDiv53 nuq with q7|⟨q7,f1⟩
      ·linarith only[t3,t0,t5,w4,w6,w1,o8,o5,hk,j2,wax0,wax1,wax2,q0,j9,q8,g9,q7]
      ·have q4:=q7
       have f3:=f1
       rcases splitGap53 h.q.hp (by decide) (0) with j1|j1
       ·exfalso;linarith only[t0,vr,j1]
       ·linarith only[t3,t5,w4,w6,w1,o8,o5,ie,hk,j2,wax0,wax1,wax2,j9,q8,g9,j1]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q6|q6
    ·linarith only[t0,t5,h.q.ha,w4,w6,w1,o8,o5,un,av,cm,hs,hX,lmu2,xmu2,j2,y2,y,q0,q6]
    ·linarith only[t0,t5,w4,w6,w1,o8,o5,un,uv,av,cm,hk,lmu2,xmu2,xmu,j2,y2,y,q0,q6]
   ·rcases nearDiv53 nuq2 with q6|⟨q6,q2⟩
    ·rcases nu with q5|q5
     ·linarith only[t0,t5,w4,w6,w1,o8,o5,un,av,cm,ie,hk,lmu,xmu,j2,y2,y,q0,q6,q5]
     ·linarith only[t0,t5,w4,w6,w1,o8,o5,un,uv,cm,hk,lmu2,xmu2,j2,y2,y,q0,q6,q5]
    ·rcases nu with q5|q5
     ·linarith only[t0,t5,w4,w6,w1,o8,o5,un,av,ue,cm,hk,rv,lmu,xmu,j2,y2,y,q2,q5]
     ·rcases h.bucket hg with q8|⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3⟩
      ·exfalso;linarith only[j2,q8]
      ·linarith only[t0,t5,w4,w6,w1,o8,ut,uv,ue,hk,rv,xmu2,j2,y2,y,q6,q2,q5,j3]
      ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
       ·rcases nearDiv53 nuq with q4|⟨q4,f3⟩
        ·linarith only[t0,t5,w4,w6,w1,o8,um,ut,hk,xmu2,y2,y,q6,q2,q5,q8,j3,q7,q4]
        ·linarith only[t5,h.q.hr,h.q.hK,w1,o8,o5,ur,ue,hk,xmu,y2,y,q2,q8,j3,q7,q4,f3]
       ·have vr:=hv q7
        rcases nearDiv53 nuq with q4|⟨q4,f3⟩
        ·linarith only[t0,t5,w4,w6,w1,o8,o5,hk,xmu2,y2,y,q6,q2,q5,q8,j3,q7,g0,q4]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j1|j1
         ·exfalso;linarith only[t0,vr,j1]
         ·linarith only[t5,w4,w6,w1,o8,o5,ie,hk,xmu,y2,y,q2,q8,j3,q7,g0,q4,f3,j1]
      ·linarith only[t0,t5,w4,w6,w1,o8,ut,uv,ue,cm,hk,rv,xmu2,y2,y,q6,q2,q5,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f4⟩|⟨j2,f4⟩|⟨j2,f4⟩
  ·have both73:=mainBands73 (by decide) (one j2) (mainY j2) (mainY j2)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[t1,t2,t7,w4,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,t2,t7,w4,h.so,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·linarith only[t3,t8,t0,t1,t7,w4,w1,o8,o5,av,hg,la,hw,high.eq,wax0,wax1,wax2,j4]
   ·rcases fee73 with ⟨q0,j0⟩
    ·linarith only[t3,t4,t8,t0,t5,w4,h.so,w1,o8,o5,un,av,hg,la,high.eq,wax0,wax1,j0]
   ·rcases fee73 with ⟨q0,j0,j4,j7⟩
    ·linarith only[t3,t0,t5,t2,w4,w1,o8,o5,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j7]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·linarith only[t3,t4,t0,t5,t2,w4,w1,o8,o5,un,av,hg,la,high.eq,wax0,wax1,wax2,j4]
   ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·linarith only[t3,t8,t0,t2,w1,o7,uv,av,lm,high.eq,high.w2,j2,wax0,wax1,wax2,q2,j9]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·rcases step53 p (373) with q5|q5
      ·linarith only[t3,t8,t1,t2,w1,ut,high.eq,j2,wax0,wax1,wax2,q0,j0,j4,j7,j6,q5]
      ·rcases h.vCases with q8|⟨q8,j3,f0,j5,g8,g9⟩
       ·rcases step53 k (106) with q7|q7
        ·linarith only[t3,t8,t1,t7,w1,ut,lm,high.w2,j2,wax0,wax1,wax2,q0,j4,j6,q5,q7]
        ·linarith only[t3,t8,t0,t7,w1,ut,high.eq,j2,wax0,wax1,wax2,q0,j4,j7,j6,q8,q7]
       ·linarith only[t3,t8,t0,t2,w1,o5,high.eq,high.w2,j2,wax0,wax1,wax2,j7,j6,q8,j3,g9]
    ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·linarith only[t3,t8,t0,w1,ut,lm,high.eq,high.w5,j2,wax0,wax1,wax2,q0,j0,j7,q6,j9]
     ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,t8,t0,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,t8,t1,t2,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,t0,t2,w1,o7,uv,av,lm,high.eq,high.w2,j2,wax0,y7,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,t0,t1,t2,w1,ut,high.eq,high.w2,j2,wax0,y7,q0,j4,j7,q2]
     ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,t0,w1,ut,lm,high.eq,high.w5,j2,wax0,y7,q0,j0,j7,q6,q9]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,t0,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,t0,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
    ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,t0,t2,w1,o7,uv,av,lm,high.eq,high.w2,j2,wax1,ge8,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,t0,t1,t2,w1,ut,high.eq,high.w2,j2,wax1,ge8,q0,j4,j7,q2]
     ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,t0,w1,ut,lm,high.eq,high.w5,j2,wax1,ge8,q0,j0,j7,q6,q9]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,t0,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,t0,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,t0,t5,w4,w1,o8,o5,un,av,lm,la,high.eq,high.w2,j2,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,t0,t5,w4,w1,o8,o5,un,av,lm,la,high.eq,high.w2,j2,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,t0,t5,w4,w1,o8,o5,un,av,lm,la,high.eq,high.w2,j2,f4,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x355
section ProofsLocalPay72PriceProofG12863x359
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
theorem pay72PriceProofG12863x359:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,7532062924,16136714729,-15628380925,-211431789,0,30000000000,30000005000,796264247,4555926983,-14225039205,30000000100,1124331154,1526075462,17619354⟩ 332728001:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t7:=h.q.ha;have t8:=h.q.hX;have w0:=h.limit;have w1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q3,f7,g7⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩
  ·have fee73:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩
   ·linarith only[t3,o9,t5,w1,o8,o5,un,ue,ezr,kz,hz.hw,q3,f7,g7,j7]
   ·linarith only[t3,o9,t5,o8,o5,un,ue,ezr,kz,hz.hw,q3,f7,g7,j7,f6]
  ·have fee73:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.fix with q0|⟨q0,j0,j4⟩
   ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j6⟩
    ·rcases h.noGPay with q5|⟨q5,q9⟩|q5
     ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q5]
     ·exfalso;linarith only[q0,q5]
     ·rcases h.zeros60 with ⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩|⟨q8,j3,f0,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q2,q5,j3]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,f0,j5,q7]
       ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,h.pay.floor,ut,erz,q1,q3,q0,q2,q7]
       ·linarith only[t3,t4,t8,o9,w1,w0,o5,ut,ez,ezr,erz,hz.hw,q1,q3,q2,f1]
       ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,f0,q7]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q7]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q7]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f1⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,w0,ut,ez,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,f1,q4]
        ·linarith only[t3,t4,t8,o9,w1,w0,ut,ez,erz,hz.hw,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t2,w1,w0,ut,erz,hz.hw,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,o9,t6,w1,ut,ezr,erz,q1,q3,q0,q2,j5,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q2,q7,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f3]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,f0,j5]
      ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,o9,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,f3,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,o9,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,o9,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        rcases h.zero67 with q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,q4]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,f3]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,q4]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,q4]
        ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,j5,q7,f1,g0,ve,vr,q4]
      ·rcases h.vCases with q7|⟨q7,f1,f9,g1,y0,g0⟩
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f3⟩|q4|q4|q4
        ·exfalso;linarith only[q0,q4]
        ·exfalso;linarith only[j3,q4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,erz,q1,q3,q0,q2,j5,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,o9,t6,w1,ut,erz,q1,q3,q0,q2,j5,q7,f3,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·linarith only[t3,t4,t8,o9,t1,t6,w1,ut,ez,erz,q1,q3,q0,q2,j5,q4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[q0,j1]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[t3,t4,t8,t6,w1,ut,erz,hz.hw,q1,q3,q0,q2,j5,q7,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,w1,w0,ut,erz,q1,q3,q0,q2,q4,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,f8]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q0,q2,j5,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,w0,ut,erz,q1,q3,q0,q2,j1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q2,q5,j5,q7,f1,g0,ve,vr]
    ·linarith only[t3,t4,t8,o9,t1,t2,h.pay.floor,ut,rb,erz,az,q1,q3,q0,q2,j6]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩|⟨q5,q9,j9⟩
     ·linarith only[t3,t4,t8,o9,t5,t1,t7,w1,av,erz,az,q1,q3,j4,q2,q9]
     ·linarith only[t3,t4,t8,o9,t5,t1,t7,av,erz,az,q1,q3,j4,q2,q9,j9]
  ·have fee73:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t5,t1,t7,w1,av,erz,az,q1,q3,j0,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,o9,t5,t1,t7,w1,av,erz,az,q1,q3,q2,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t5,t6,w1,w0,o5,un,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q6,j6,j8,q9]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t2,w1,w0,re,ut,ez,q1,q3,q0,q6,j8,q5,j3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q0,j8,q5,q9,g2,ve,vr,j3]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t6,w1,w0,re,ut,ez,q1,q3,q0,q6,j8,q5,j3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q0,j8,q5,q9,g2,ve,vr,j3]
  ·have fee73:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q6|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t5,t1,t7,w1,av,erz,az,q1,q3,j0,q2,q9]
   ·rcases h.zeros60 with ⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩|⟨q6,q2,j6,j8⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,o9,t5,t1,t7,w1,av,erz,az,q1,q3,q2,q9,j3]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,t1,t2,w1,w0,o5,ut,ez,ezr,q1,q3,q0,q2,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,w1,w0,ut,ez,erz,q1,q3,q0,q6,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t5,t6,w1,w0,o5,un,ezr,q1,q3,q0,j8,q9]
    ·rcases fee73 with ⟨q5,q9⟩
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w1,ut,erz,q1,q3,q6,j6,j8,q9]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t2,w1,w0,re,ut,ez,q1,q3,q0,q6,j8,q5,j3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q0,j8,q5,q9,g2,ve,vr,j3]
    ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
     ·rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t6,w1,w0,re,ut,ez,q1,q3,q0,q6,j8,q5,j3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q8,j3⟩
      ·linarith only[t3,t4,t8,t5,w1,o5,q1,q3,q0,j8,q5,q9,g2,ve,vr,j3]
  ·have fee73:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,j0,j4⟩|⟨q0,j0,j4⟩|⟨q0,j0⟩
   ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
     ·exfalso;linarith only[t1,ez,kwz,q1,q5]
     ·linarith only[t3,t4,o9,t5,h.q.hK,w1,o8,ut,uk,kwz,q3,j0,j4,q6,q5]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
     rcases h.neg hz with q5|⟨q5,q9⟩
     ·linarith only[t3,t4,t5,w1,o8,o5,q1,q3,j0,j4,q6,j8,g3,ve,q5]
     ·linarith only[t3,t4,t5,w1,o8,o5,kz,q1,q3,j0,j4,q6,g3,ve,q9]
   ·linarith only[t3,t4,t8,t5,o8,ut,uv,uk,ez,kz,kwz,q1,q3,j0,j4]
   ·linarith only[t3,t4,t8,t5,w1,o8,ut,uv,uk,ez,kz,kwz,q3,q0,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3,f7⟩|⟨q1,q3,f7⟩|⟨q1,q3⟩
  ·have fee73:=LocalBands73.low mix q1
   rcases hf with q0|q0
   ·rcases fee73 with ⟨q6,q2⟩
    ·linarith only[t4,t8,t5,w1,o8,o5,o7,un,uv,av,uk,cm,hg,ie,q3,q0,q2]
   ·rcases fee73 with ⟨q6,q2⟩
    ·linarith only[t4,t8,o9,t5,t7,w4,w6,w1,o8,ut,av,cm,hg,ie,q1,q3,q0,q2]
  ·have fee73:=LocalBands73.one mix q1 (by decide)
   rcases hf with q0|q0
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,o9,t5,w4,w6,w1,o8,ut,uv,cm,hg,ie,q1,q3,q0,q6,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,o9,t5,w4,w6,w1,o8,ut,uv,ie,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,o9,t5,w4,w6,w1,o8,ut,uv,ie,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,t5,w4,w6,w1,o8,um,ut,uv,ie,q1,q3,q0,q5,q9,f0]
   ·rcases h.far1 hg more q1 with q6|q6
    ·rcases fee73 with ⟨q5,q9,j9⟩
     ·linarith only[t4,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,cm,hg,q1,q3,q0,q6,j9]
    ·rcases h.bucket hg with q5|⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9⟩
     ·exfalso;linarith only[q6,q5]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q6,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q5,q9,f0]
     ·rcases fee73 with ⟨q8,j3,f0⟩
      ·linarith only[t4,t8,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,q1,q3,q0,q5,q9,f0]
  ·have fee73:=LocalBands73.middle mix q1 (by decide) hp
   rcases id hp with q0|⟨q0,j0⟩|q0
   ·exfalso;linarith only[q1,q0]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·linarith only[t8,o9,t5,w4,w6,w1,o8,ut,uv,cm,hg,ie,gr,q1,f7,j0,j6]
    ·exfalso;linarith only[q0,q6]
   ·rcases fee73 with ⟨q6,q2,j6⟩|⟨q6,q2⟩
    ·exfalso;linarith only[q0,q6]
    ·linarith only[t4,t8,t5,w1,o7,ut,uv,av,cm,hg,ie,gr,her,hw,f7,q0,q2]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t8,t5,w1,o7,ut,uv,av,cm,hg,ie,gr,her,hw,q1,f7,j0]
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,j0⟩
   ·linarith only[t4,t8,t5,w1,o7,ut,uv,av,cm,hg,ie,gr,her,hw,q1,q3,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hs,hL,hX,wax1,q0,q5,q9]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      linarith only[t3,t5,w4,w6,w1,o8,um,ut,uv,hg,ie,hk,hL,hX,wax1,q0,q8,j3]
     ·have q5:=q0
      obtain ⟨q8,j3⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hs,wax1,wax2,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      linarith only[t3,t5,w4,w6,w1,o8,um,ut,uv,hg,ie,hk,wax1,wax2,wax3,q0,q8,j5]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9,f2⟩:=mixCell
     linarith only[t3,o9,t5,t1,t7,w4,w6,w1,o8,o5,av,hg,hs,wax1,wax2,wax3,q0,q5,f2]
    ·rcases nearDiv53 nuq with q6|⟨q6,q2⟩
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      rcases step53 w (42) with q7|q7
      ·rcases h.vCases with q4|⟨q4,f3,y4,y8,y9,y6⟩
       ·rcases h.fix with j1|⟨j1,f8,y3⟩
        ·linarith only[t3,o9,t5,w1,o8,ut,hk,j2,wax1,wax2,wax3,q0,q6,j5,q7,q4,j1]
        ·linarith only[t3,o9,w1,o8,um,av,ie,hk,j2,wax1,wax2,wax3,q0,q6,j5,q7,q4,y3]
       ·have vr:=hv q4
        rcases splitGap53 h.q.hp (by decide) (31) with j1|j1
        ·exfalso;linarith only[h.q.he.2,h.q.hv.2,q0,q6,q4,j1]
        ·linarith only[t3,t5,w1,o8,o5,ie,hk,j2,wax1,wax2,wax3,j5,q7,q4,y6,j1]
      ·rcases step53 k (21) with q4|q4
       ·linarith only[t3,t1,w4,w6,w1,o8,um,ut,ie,hs,j2,wax1,wax2,wax3,j5,q7,q4]
       ·linarith only[t3,t5,w4,w6,w1,o8,ut,uv,ie,hk,j2,wax1,wax2,wax3,j5,q7,q4]
     ·have q5:=q0
      obtain ⟨q8,j3,f0,j5⟩:=mixCell
      exfalso;linarith only[hg,q2,q8]
   ·rcases nu with q0|q0
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,o9,t5,t7,w4,w6,w1,o8,o5,av,ur,hg,hs,rv,lmu,xmu,wax2,q0,j9]
    ·have q6:=q0
     obtain ⟨q5,q9,j9⟩:=mixCell
     linarith only[t3,o9,t5,w4,w6,w1,o8,o5,un,uk,ue,ie,j2,wax0,wax1,wax2,j9]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q6|q6
    ·linarith only[o9,t5,t1,t7,w4,w6,w1,o8,o5,av,cm,hk,hX,lmu2,xmu2,j2,y2,y,q0,q6]
    ·linarith only[o9,t5,t7,w4,w6,w1,o8,o5,un,av,cm,hk,lmu2,xmu2,xmu,j2,y2,y,q0,q6]
   ·rcases nearDiv53 nuq2 with q6|⟨q6,q2⟩
    ·rcases nu with q5|q5
     ·linarith only[o9,t5,t7,w4,w6,w1,o8,o5,un,av,cm,hk,xmu2,lmu,xmu,j2,y2,y,q0,q5]
     ·linarith only[o9,t5,w4,w6,w1,o8,ut,uv,cm,ie,hk,lmu2,xmu2,j2,y2,y,q0,q6,q5]
    ·rcases nu with q5|q5
     ·linarith only[o9,t5,t7,h.q.hs,w4,w6,w1,o8,o5,un,av,cm,hk,lmu,xmu,j2,y2,y,q2,q5]
     ·linarith only[o9,t5,w4,w6,w1,o8,o5,un,uk,ue,cm,ie,xmu2,j2,y2,y,q6,q2,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f4⟩|⟨j2,f4⟩|⟨j2,f4⟩
  ·have both73:=mainBands73 (by decide) (one j2) (mainY j2) (mainY j2)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[t1,h.q.hv.2,t7,w4,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,h.q.hv.2,t7,w4,h.so,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·linarith only[t3,t8,t1,w4,h.so,w1,o8,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j4]
   ·rcases fee73 with ⟨q0,j0⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·linarith only[t3,t4,t8,t1,t7,w4,w1,o8,o5,av,hg,ie,la,high.eq,wax0,wax1,j0,q6]
     ·linarith only[t3,t4,t8,o9,t5,w4,h.so,w1,o8,ut,av,ie,high.eq,j2,wax0,wax1,j0,q6]
   ·rcases fee73 with ⟨q0,j0,j4,j7⟩
    ·linarith only[t3,o9,t5,w4,w1,o8,o5,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,j7]
   ·rcases fee73 with ⟨q0,j0,j4⟩
    ·rcases step53 r (89) with q6|q6
     ·linarith only[t3,t4,t1,t7,w4,w1,o8,o5,av,hg,ie,la,high.eq,wax0,wax1,wax2,j4,q6]
     ·rcases h.vCases with q5|⟨q5,q9,j9,f2,g6,g2⟩
      ·rcases h.uCases with q8|⟨q8,j3,f0,j5,g8⟩
       ·rcases step53 a (0) with q7|q7
        ·linarith only[t3,t4,o9,t5,w1,o8,o5,high.eq,j2,wax0,wax1,wax2,j4,q6,q5,q8,q7]
        ·rcases step53 k (83) with q4|q4
         ·linarith only[t3,t4,t1,w4,h.so,w1,o8,o5,ie,j2,wax0,wax1,wax2,j4,q6,q8,q4]
         ·linarith only[t3,t4,o9,t5,w1,o8,o5,hg,high.eq,wax0,wax1,wax2,j4,q5,q8,q7,q4]
       ·linarith only[t3,t4,o9,t5,w4,h.so,w1,o8,um,hg,high.eq,wax0,wax1,wax2,j4,q5,j3,f0]
      ·linarith only[t3,t4,t5,w4,h.so,w1,o8,o5,hg,ie,high.eq,wax0,wax1,wax2,j4,q5,q9,g2]
   ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·linarith only[t3,t8,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax0,wax1,wax2,j0,q2,j9]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
      ·rcases step53 p (373) with q8|q8
       ·exfalso;linarith only[t0,t1,h.q.hv.2,high.eq,j2,wax0,j0,j7,q5,q8]
       ·linarith only[t3,t8,t0,t1,t7,w1,ut,hg,lm,high.w2,wax0,wax1,wax2,q0,j6,q5,q8]
      ·rcases h.vCases with q8|⟨q8,j3,f0,j5,g8,g9⟩
       ·rcases step53 p (399) with q7|q7
        ·linarith only[t3,t8,w1,ut,ie,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6,q5,q8,q7]
        ·linarith only[t3,t8,o9,t5,w1,ut,high.eq,j2,wax0,wax1,wax2,q0,j0,j6,q5,q8,q7]
       ·linarith only[t3,t8,t5,w1,o5,ie,high.eq,j2,wax0,wax1,wax2,j7,j6,q5,q8,j3,g9]
    ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
     ·rcases fee73 with ⟨q5,q9,j9,_⟩
      ·linarith only[t3,t8,t5,w1,ut,lm,high.eq,high.w5,j2,wax0,wax1,wax2,q0,j0,j7,q6,j9]
     ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
    ·rcases fee73 with ⟨q6,q2,j6,_⟩
     ·linarith only[t3,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,wax1,wax2,q0,j0,j7,j6]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax0,y7,j0,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t5,t1,w1,ut,high.eq,high.w2,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,t5,w1,ut,lm,high.eq,high.w5,j2,wax0,y7,q0,j0,j7,q6,q9]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax0,y7,q0,j0,j7,q2]
    ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7⟩|⟨q0,j0,j4,j7,f6⟩|⟨q0,j0,j4,j7,f6⟩
     ·rcases h.cash67 with q6|⟨q6,q2⟩
      ·exfalso;linarith only[q0,q6]
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,o9,t5,w1,av,ie,lm,high.eq,high.w2,j2,wax1,ge8,j0,q2,q9]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t5,t1,w1,ut,high.eq,high.w2,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases h.vCases with q6|⟨q6,q2,j6,j8,g5,g3⟩
      ·rcases fee73 with ⟨q5,q9⟩
       ·linarith only[t3,t4,t8,t5,w1,ut,lm,high.eq,high.w5,j2,wax1,ge8,q0,j0,j7,q6,q9]
      ·exfalso;linarith only[t0,t5,high.w2,j4,q6,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
     ·rcases fee73 with ⟨q6,q2⟩
      ·linarith only[t3,t4,t8,o9,t1,w1,ut,ie,lm,high.eq,j2,wax1,ge8,q0,j0,j7,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,o9,t5,w4,w1,o8,o5,un,av,ie,lm,la,high.eq,j2,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,o9,t5,w4,w1,o8,o5,un,av,ie,lm,la,high.eq,j2,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t4,t8,o9,t5,w4,w1,o8,o5,un,av,ie,lm,la,high.eq,j2,f4,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x359
