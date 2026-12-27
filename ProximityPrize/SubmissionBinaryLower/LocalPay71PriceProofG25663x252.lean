import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofG25663x252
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
theorem pay71PriceProofG25663x252:MixRules62 .aux 512 ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m2:=h.q.hr;have m4:=h.q.hX;have m6:=h.limit;have m7:=h.cz;have m9:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f4,g4⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩
   ·linarith only[w9,m1,m9,h.so,m7,w3,t9,un,ur,ue,ezr,kwz,q8,f4,g4,j6]
   ·linarith only[w9,m1,m9,h.so,w3,t9,un,ur,ue,ezr,kwz,q8,f4,g4,j6,f7]
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,m9,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,w1,av,ezr,erz,q3,q8,q7,q2]
     ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,w1,av,ezr,erz,q3,q8,q7,q2,j4]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩|⟨q5,j5,f1⟩
      ·linarith only[w9,m0,m4,w4,w7,w8,m9,m7,av,ezr,erz,az,q3,q8,q4,q2,j5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m9,av,ezr,erz,az,q3,q8,q4,q2,j5,f1]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,m4,w7,w8,m9,m7,m6,re,ut,ez,q3,q8,q4,q0,q7,q2]
     ·linarith only[w9,m0,m4,w7,w8,m9,m6,re,ut,ez,q3,q8,q4,q0,q7,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·linarith only[w9,m0,m4,w7,m2,m9,m7,ut,ez,erz,q3,q8,q0,j3,q9,q2,q5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q5]
      ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,re,ut,q3,q8,q0,q2,q5,j5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,erz,q3,q8,q0,j3,q2,q5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q5]
     ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m6,ut,erz,q3,q8,q0,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w4,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w4,w8,m2,m9,m7,ut,ezr,q3,q8,q0,q2,q5,j5,q1]
       ·linarith only[w9,m0,m4,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,ut,ez,hz.hw,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,ut,erz,hz.hw,q3,q8,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m6,re,ut,q3,q8,q4,q0,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,re,ut,erz,q3,q8,q0,j3,q9,q2]
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,re,ut,erz,q3,q8,q0,j3,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w4,m2,m9,m7,ut,ezr,erz,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,j5,q1]
       ·linarith only[w9,m0,m4,w4,m2,m9,m7,m6,ut,ez,erz,hz.hw,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,hz.hw,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,hz.hw,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,hz.hw,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,hz.hw,q3,q8,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,hz.hw,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,hz.hw,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,hz.hw,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m6,ut,ez,q3,q8,q4,q0,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w4,m2,m9,m7,ut,ezr,erz,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,j5,q1]
       ·linarith only[w9,m0,m4,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,erz,q3,q8,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,hz.hw,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m9,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q2,q1]
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m6,ut,ez,q3,q8,q4,q0,q9,q2,j4]
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,m9,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,w1,un,ezr,az,hz.hw,q3,q8,q7,q2]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩
      ·linarith only[w9,m0,m4,w7,w8,m9,m7,un,ez,ezr,az,hz.hw,q3,q8,q4,q2,j5]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m9,m7,m6,re,ut,ez,q3,q8,q4,q0,q7,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,re,ut,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,re,ut,erz,q3,q8,q0,j3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,m9,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m9,m7,w1,un,av,ez,ezr,hz.hw,q3,q8,q7,q2]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩
      ·linarith only[w9,m0,m4,w7,w8,m9,m7,av,ez,ezr,az,hz.hw,q3,q8,q4,q2,j5]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m9,m7,m6,re,ut,ez,q3,q8,q4,q0,q7,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q8,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,re,ut,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,re,ut,erz,q3,q8,q0,j3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m9,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7⟩|⟨q4,j1,j7⟩|⟨q4,j1⟩
   ·rcases h.fix with q0|⟨q0,q7,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
     ·exfalso;linarith only[w7,ez,kwz,q3,q6]
     ·rcases h.neg hz with q5|⟨q5,j5⟩
      ·rcases h.vCases with q1|⟨q1,j8,g3,g5,g8,g7⟩
       ·linarith only[w9,m0,m1,h.q.hK,m9,m7,w3,ut,q8,q4,j1,j7,q0,q6,q5,q1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        linarith only[w9,m0,m1,m9,m7,w3,t9,q3,q8,j1,j7,q5,q1,g5,g7,ve]
      ·rcases h.vCases with q1|⟨q1,j8,g3,g5,g8,g7⟩
       ·linarith only[w9,m0,m1,m9,m7,w3,ut,q8,q4,j1,j7,q0,q6,q5,j5,q1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        linarith only[w9,m0,m1,m9,m7,w3,t9,kz,q3,q8,j1,j7,j5,q1,g7,ve]
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases h.uCases with q5|⟨q5,j5,f1,f5,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
       ·exfalso;linarith only[w7,ez,kwz,q3,q1]
       ·linarith only[w9,m0,m1,h.q.hK,m9,m7,w3,kwz,q8,q4,j1,j7,q0,q7,q5,q1]
      ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
       ·exfalso;linarith only[w7,ez,kwz,q3,q1]
       ·rcases step53 T (10) with j2|j2
        ·linarith only[w9,m0,w6,m1,m9,m7,uk,q3,q8,j1,j7,q7,q2,q5,f1,q1,j2]
        ·rcases h.neg hz with j9|⟨j9,y3⟩
         ·rcases splitGap53 h.modT (by decide) (2) with f0|f0
          ·exfalso;linarith only[um,j2,f0]
          ·linarith only[w9,m0,w6,m1,m9,m7,w3,um,uk,q8,j1,j7,q7,q1,j9,f0]
         ·linarith only[w9,m0,m1,m9,m7,w3,um,kwz,q8,q4,j1,j7,q7,q2,f1,q1,j9]
   ·linarith only[w9,m0,m4,w6,m9,w3,um,ut,uv,uk,ez,kwz,q3,q8,j1,j7]
   ·linarith only[w9,m0,m4,w6,m9,m7,w3,um,ut,uv,uk,ez,kwz,q8,q4,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m4:=h.q.hX;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f4⟩|⟨q3,q8,f4⟩|⟨q3,q8⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases h.fix with q4|⟨q4,j1,j7⟩
   ·rcases hf with q0|q0
    ·rcases fee73 with ⟨q6,q2⟩
     ·rcases step53 p (20429) with q5|q5
      ·rcases step53 w (-5126) with q1|q1
       ·exfalso;linarith only[w7,w8,m3,h.q.hK,w1,ie,q5,q1]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j2|j2
        ·linarith only[m0,m4,w6,w7,w8,m3,h.q.hK,m9,m7,w1,ut,cm,q8,q4,q0,q2,q1,j2]
        ·linarith only[m0,m4,w6,w7,w8,m3,h.q.hK,m9,m7,w1,ut,cm,hg,q8,q4,q0,q2,j2]
      ·rcases step53 w (-5126) with q1|q1
       ·rcases h.bucket hg with j2|⟨j2,f3⟩|⟨j2,f3⟩|⟨j2,f3⟩
        ·rcases step53 p (20433) with j9|j9
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f0|f0
          ·linarith only[h.q.hc,m0,m4,w6,w7,w8,m3,h.q.hK,m9,m7,w1,ut,q8,q4,q2,j2,j9,f0]
          ·exfalso;linarith only[w7,w8,ut,lf,q4,q1,j9,f0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f0|f0
          ·linarith only[h.q.hc,m0,m4,w6,w7,w8,h.q.hK,m9,m7,ut,lf,q8,q4,q0,q2,j2,f0]
          ·linarith only[h.q.hc,m0,m4,w6,w7,w8,m9,m7,ut,hg,lf,q8,q4,q0,q2,q1,f0]
        ·linarith only[m0,m4,w6,w7,w8,m3,h.q.hK,m9,m7,w1,ut,lf,q8,q4,q0,q2,j2,f3]
        ·linarith only[m0,m4,w6,w7,w8,m3,h.q.hK,m9,m7,w1,ut,lf,q8,q4,q0,q2,j2,f3]
        ·linarith only[m0,m4,w6,w7,w8,m3,h.q.hK,m9,m7,w1,ut,lf,q8,q4,q0,q2,j2,f3]
       ·rcases h.vCases with j2|⟨j2,f3,y8,o4,o5,y9⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j9|j9
         ·linarith only[m0,m4,w6,w8,h.q.hK,m9,m7,ut,cm,q8,q4,q0,q2,q5,q1,j2,j9]
         ·linarith only[m0,m4,w6,w8,h.q.hK,m9,m7,ut,cm,hg,q8,q4,q0,q2,q5,j2,j9]
        ·linarith only[m0,m4,w6,w8,m9,m7,w1,uk,cm,hg,lf,q8,q4,q0,q2,j2,f3,y9]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[m0,m4,w6,m1,w7,m3,m9,x0,m7,w3,ut,cm,hg,q3,q8,q4,q0,q2]
   ·rcases hf with q0|q0
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[m0,m4,w6,w7,w8,m9,m7,w3,w1,um,av,uk,cm,hg,q8,j7,q0,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[m0,m4,w6,m1,w7,m3,m9,x0,m7,w3,av,cm,hg,q3,q8,q4,q0,q2]
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,j4⟩
     ·linarith only[m0,w6,w8,m9,x0,m7,w3,um,ut,uv,cm,hg,q3,q8,q4,q0,j4]
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,w8,m9,x0,m7,w3,um,ut,uv,q3,q8,q4,q0,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,w8,m9,x0,m7,w3,um,ut,uv,q3,q8,q4,q6,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,w8,m9,x0,m7,w3,um,ut,uv,q3,q8,q4,q6,q2,f1]
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,j4⟩
     ·linarith only[m0,w6,m1,w7,m3,m9,x0,m7,w3,t9,av,cm,hg,q3,q8,q4,q0,j4]
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,m1,w7,m3,m9,x0,m7,w3,t9,av,q3,q8,q4,q0,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,m1,w7,m3,m9,x0,m7,w3,t9,av,q3,q8,q4,q6,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,m1,w7,m3,m9,x0,m7,w3,t9,av,q3,q8,q4,q6,q2,f1]
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[q3,q4]
   ·rcases fee73 with ⟨q0,q7,j3⟩|⟨q0,q7⟩
    ·rcases hf with q6|q6
     ·linarith only[m4,w6,w8,m9,x0,m7,w3,um,ut,uv,cm,hg,q3,f4,j1,j3,q6]
     ·rcases h.vCases with q5|⟨q5,j5,f1,f5,g9,y1⟩
      ·rcases h.uCases with q1|⟨q1,j8,g3,g5,g8⟩
       ·rcases h.bucket hg with j2|⟨j2,f3⟩|⟨j2,f3⟩|⟨j2,f3⟩
        ·linarith only[h.q.hc,m4,m1,m9,m7,w3,t9,ef,gr,her,q3,f4,j1,j3,q5,q1,j2]
        ·linarith only[m4,w6,m1,w7,m3,m9,x0,m7,w3,t9,f4,q4,j1,j3,q6,q1,j2,f3]
        ·linarith only[m4,w6,m1,w7,m3,m9,x0,m7,w3,t9,f4,q4,j1,j3,q6,q1,j2,f3]
        ·linarith only[m4,w6,m1,w7,m3,m9,x0,m7,w3,t9,f4,q4,j1,j3,q6,q1,j2,f3]
       ·linarith only[m4,w6,m1,m9,m7,w3,um,cm,hg,ef,f4,q4,j1,j3,q6,q5,j8,g3]
      ·rcases step53 r (513) with q1|q1
       ·exfalso;linarith only[hg,q4,q6,j5,f5,q1]
       ·linarith only[m4,w6,m1,m9,x0,m7,w3,t9,cm,q3,f4,j1,j3,q6,q5,j5,y1,q1]
    ·exfalso;linarith only[q4,q0]
   ·rcases fee73 with ⟨q0,q7,j3⟩|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·linarith only[m0,m4,w6,w7,w8,m9,m7,w1,um,ut,av,cm,gr,her,hw,f4,q4,q7]
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·linarith only[m0,m4,w6,w7,w8,m9,m7,w1,um,ut,av,cm,gr,her,hw,q3,f4,j1]
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·linarith only[m0,m4,w6,w7,w8,m9,m7,w1,um,ut,av,cm,gr,her,hw,q3,q8,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w3:=h.pay.pos;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m1:=h.q.hi;have m3:=h.q.ha;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     linarith only[w9,w6,m1,w7,m3,m9,x0,m7,w3,t9,av,hg,hk,hL,hX,wax1,q4,q6,q2]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5⟩:=mixCell
      linarith only[w9,w6,w8,m9,x0,m7,w3,um,ut,uv,hg,hk,hL,hX,wax1,q4,q5,j5]
     ·have q6:=q4
      obtain ⟨q5,j5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4,f9⟩:=mixCell
     linarith only[w9,w6,m1,w7,m3,m9,x0,m7,w3,t9,av,hg,hk,wax1,wax2,wax3,q4,q6,f9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      linarith only[w9,w6,w8,m9,x0,m7,w3,um,ut,uv,hg,hk,wax1,wax2,wax3,q4,q5,f5]
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4,f9⟩:=mixCell
     linarith only[w9,w6,m1,w7,m3,m9,x0,m7,w3,t9,av,hg,hk,wax1,wax2,wax3,q4,q6,f9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      linarith only[w9,w6,w8,m9,x0,m7,w3,um,ut,uv,hk,j0,wax1,wax2,wax3,q4,q0,f5]
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4⟩:=mixCell
     linarith only[w9,w6,w7,m3,m9,x0,m7,w3,t9,re,av,ue,hg,hk,lmu,xmu,wax2,q4,j4]
    ·have q0:=q4
     obtain ⟨q6,q2,j4⟩:=mixCell
     rcases h.vCases with q5|⟨q5,j5,f1,f5,g9,y1⟩
     ·rcases nearDiv53 nuq with q1|⟨q1,j8⟩
      ·linarith only[w9,w6,w8,m9,x0,m7,w3,um,ut,hk,j0,wax0,wax1,wax2,q4,j4,q5,q1]
      ·have j2:=q1
       have f3:=j8
       rcases h.cash67 with j9|⟨j9,y3⟩
       ·linarith only[w9,h.q.hr,h.q.hK,m9,m7,w3,re,ut,ue,hk,j0,wax0,wax1,wax2,j4,q5,j9]
       ·linarith only[w9,m9,m7,w3,re,av,uk,ue,ie,hk,j0,wax0,wax1,wax2,j4,q5,j9,y3]
     ·have vr:=hv q5
      linarith only[w9,w6,m1,m9,x0,m7,w3,t9,hk,j0,wax0,wax1,wax2,j4,q5,y1,vr]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·linarith only[w6,m1,w7,m3,m9,x0,m7,w3,t9,av,cm,hs,hX,lmu2,xmu2,j0,y2,y,q4,q0]
    ·linarith only[w6,m1,w7,m3,m9,x0,m7,w3,t9,av,cm,hk,lmu2,xmu2,xmu,j0,y2,y,q4,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q6|q6
     ·linarith only[w6,m1,w7,m3,m9,x0,m7,w3,t9,av,cm,hk,lmu,xmu,j0,y2,y,q4,q0,q6]
     ·linarith only[w6,w8,m9,x0,m7,w3,um,ut,uv,cm,hk,lmu2,xmu2,j0,y2,y,q4,q0,q6]
    ·rcases nu with q6|q6
     ·linarith only[w6,m1,w7,m3,m9,x0,m7,w3,t9,av,ue,cm,hk,lmu,xmu,j0,y2,y,q7,q6]
     ·rcases h.bucket hg with q5|⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5⟩
      ·exfalso;linarith only[j0,q5]
      ·linarith only[w6,w8,m9,x0,m7,w3,ut,uv,ue,hk,rv,xmu2,j0,y2,y,q0,q7,q6,j5]
      ·rcases h.vCases with q1|⟨q1,j8,g3,g5,g8,g7⟩
       ·rcases nearDiv53 nuq with j2|⟨j2,f3⟩
        ·linarith only[w6,w8,m9,x0,m7,w3,um,ut,hk,xmu2,y2,y,q0,q7,q6,q5,j5,q1,j2]
        ·rcases h.cash67 with j9|⟨j9,y3⟩
         ·linarith only[h.q.hr,h.q.hK,m9,m7,w3,re,ut,ue,hk,xmu,y2,y,q7,q5,j5,q1,j2,f3,j9]
         ·linarith only[m9,m7,w3,re,av,uk,ue,ie,hk,xmu,y2,y,q7,q5,j5,q1,j2,f3,j9,y3]
       ·have vr:=hv q1
        linarith only[w6,m1,m9,x0,m7,w3,t9,hk,xmu2,y2,y,q0,q7,q6,q5,j5,q1,g7,vr]
      ·linarith only[w6,m9,x0,m7,w3,re,ut,uv,ue,cm,hk,rv,xmu2,y2,y,q0,q7,q6,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m4:=h.q.hX;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f8⟩|⟨j0,f8⟩|⟨j0,f8⟩
  ·have both73:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·rcases step53 r (511) with q0|q0
     ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,high.eq,wax0,q0]
     ·rcases h.uCases with q6|⟨q6,q2,j4,f9,g6⟩
      ·rcases splitGap53 h.q.hp (by decide) (255) with q5|q5
       ·exfalso;linarith only[w6,q0,q5]
       ·exfalso;linarith only[w7,w8,m9,x0,ie,hw,wax0,q5]
      ·exfalso;linarith only[w7,w8,m9,x0,hg,hw,high.eq,wax0,j4]
   ·rcases fee73 with ⟨q4,j1⟩
    ·linarith only[w9,m0,m4,w6,w7,m3,m9,x0,m7,w3,t9,av,hg,la,high.eq,wax0,wax1,j1]
   ·rcases fee73 with ⟨q4,j1,j7,j6⟩
    ·linarith only[w9,w6,w7,m3,m9,x0,m7,w3,t9,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j6]
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·rcases splitGap53 h.q.hp (by decide) (178) with q0|q0
     ·exfalso;linarith only[w6,w7,w8,m3,m9,x0,hg,high.eq,wax0,q0]
     ·rcases h.uCases with q6|⟨q6,q2,j4,f9,g6⟩
      ·rcases h.vCases with q5|⟨q5,j5,f1,f5,g9,y1⟩
       ·rcases step53 r (358) with q1|q1
        ·exfalso;linarith only[w7,m3,m9,x0,hg,ie,high.eq,wax0,q0,q1]
        ·linarith only[w9,m0,w6,m1,m9,x0,m7,w3,t9,j0,wax0,wax1,wax2,j7,q6,q5,q1]
       ·linarith only[w9,m0,w6,m1,m9,x0,m7,w3,t9,hg,high.eq,wax0,wax1,wax2,j7,q6,q5,j5]
      ·linarith only[w9,m0,w6,m1,w7,m9,x0,m7,w3,um,hg,high.eq,wax0,wax1,wax2,j7,q2,j4]
   ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exfalso;linarith only[q4,q0]
     ·rcases fee73 with ⟨q6,q2,j4,_⟩
      ·linarith only[w9,m4,w6,w7,w8,m9,m7,w1,av,lm,high.eq,high.w2,j0,wax0,wax1,wax2,q7,j4]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·rcases step53 p (1653) with q6|q6
      ·linarith only[w9,m4,w7,w8,m9,m7,ut,high.eq,j0,wax0,wax1,wax2,q4,j1,j7,j6,j3,q6]
      ·rcases step53 k (426) with q5|q5
       ·linarith only[w9,m4,w6,m3,m9,m7,ut,lm,high.eq,high.w2,j0,wax0,wax1,wax2,q4,j3,q6,q5]
       ·linarith only[w9,m4,w6,w8,m9,m7,ut,av,high.eq,high.w2,j0,wax0,wax1,wax2,q4,j6,j3,q5]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,j4,f9,g6,y0⟩
      ·linarith only[w9,m4,w6,m3,m9,m7,ut,lm,high.eq,j0,wax0,wax1,wax2,q4,j1,j6,j3,q6]
      ·exfalso;linarith only[w6,m1,high.w2,j7,q6,q2]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·linarith only[w9,m4,w7,w8,m9,m7,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q4,j1,j6,j3]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·linarith only[w9,m4,w6,w7,m9,m7,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q4,j1,j6,j3]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases fee73 with ⟨q6,q2⟩
       ·linarith only[w9,m0,m4,w6,w7,w8,m9,m7,w1,av,lm,high.eq,high.w2,j0,wax0,y7,q7,q2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,w7,w8,m9,m7,ut,high.eq,high.w2,j0,wax0,y7,q4,j7,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,m9,m7,ut,ie,lm,high.eq,high.w2,high.w5,j0,wax0,y7,q4,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w7,w8,m9,m7,ut,ie,lm,high.eq,j0,wax0,y7,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,w7,m9,m7,ut,ie,lm,high.eq,j0,wax0,y7,q4,j1,j6,q7]
    ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases fee73 with ⟨q6,q2⟩
       ·linarith only[w9,m0,m4,w6,w7,w8,m9,m7,w1,av,lm,high.eq,high.w2,j0,wax1,ge8,q7,q2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,w7,w8,m9,m7,ut,high.eq,high.w2,j0,wax1,ge8,q4,j7,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,m9,m7,ut,ie,lm,high.eq,high.w2,high.w5,j0,wax1,ge8,q4,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w7,w8,m9,m7,ut,ie,lm,high.eq,j0,wax1,ge8,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,w7,m9,m7,ut,ie,lm,high.eq,j0,wax1,ge8,q4,j1,j6,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[m0,m4,w6,m1,m9,m7,w3,t9,un,av,lm,la,high.eq,high.w2,j0,f8,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[m0,m4,w6,m1,m9,m7,w3,t9,un,av,lm,la,high.eq,high.w2,j0,f8,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[m0,m4,w6,m1,m9,m7,w3,t9,un,av,lm,la,high.eq,high.w2,j0,f8,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x252
section ProofsLocalPay71PriceProofG25663x232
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
theorem pay71PriceProofG25663x232:MixRules62 .aux 256 ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m2:=h.q.hr;have m4:=h.q.hX;have m6:=h.limit;have m7:=h.cz;have m8:=h.bi;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f4,g4⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·linarith only[w9,w8,m2,m8,x0,m7,w3,re,un,ezr,q3,q8,f4,g4,j6,q0]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[w9,w7,w8,m2,x0,m7,w3,ut,ez,q3,q8,f4,g4,j6,q0,q6]
     ·linarith only[w9,w7,m2,m8,x0,m7,w3,t9,un,ezr,q3,q8,f4,g4,j6,q6]
    ·linarith only[w9,h.q.hi,m8,x0,m7,w3,ut,ez,ezr,q3,q8,f4,g4,j6,q0,q7,j3]
    ·linarith only[w9,h.q.hi,m8,x0,m7,w3,ut,ez,ezr,q3,q8,f4,g4,j6,q0,q7,j3]
    ·linarith only[w9,h.q.hi,m8,x0,m7,w3,ut,ez,ezr,q3,q8,f4,g4,j6,q0,q7,j3]
    ·linarith only[w9,m8,x0,m7,w3,ut,ez,erz,q3,q8,f4,g4,j6,q0,q7,j3,q9]
    ·linarith only[w9,w7,m8,x0,m7,w3,ut,ez,q3,q8,f4,g4,j6,q0,q7,j3,q9]
   ·linarith only[w9,w7,w8,m2,m8,x0,w3,t9,un,ezr,q3,q8,f4,g4,j6,f7]
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,h.b0,x0,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q5|q5
      ·linarith only[w9,m0,m4,w4,w7,w8,m8,m7,av,ezr,erz,az,q3,q8,q7,q2,q5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,w1,av,ezr,erz,q3,q8,q2,q5]
     ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,w1,av,ezr,erz,q3,q8,q7,q2,j4]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩|⟨q5,j5,f1⟩
      ·linarith only[w9,m0,m4,w4,w7,w8,m8,m7,av,ezr,erz,az,q3,q8,q4,q2,j5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m8,av,ezr,erz,az,q3,q8,q4,q2,j5,f1]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q7,q2]
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m6,ut,ez,q3,q8,q4,q0,q7,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q5]
      ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,w1,ut,ez,erz,q3,q8,q0,q2,q5]
      ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,re,ut,q3,q8,q0,q2,q5,j5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,j3,q2,q5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q5]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q5]
     ·linarith only[w9,m0,m4,w4,w7,w8,m8,m6,ut,erz,q3,q8,q4,q0,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w4,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,j5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m6,ut,ez,q3,q8,q4,q0,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,ut,ez,erz,q3,q8,q0,j3,q9,q2]
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,ut,ez,erz,q3,q8,q0,j3,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w4,m2,m8,m7,t9,ut,ez,ezr,q3,q8,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q2,q5,j5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q5,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m6,ut,ez,q3,q8,q4,q0,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w4,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,ut,ez,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,j5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q5,q1]
       ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q0,q2,q1,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m4,w8,m2,m8,m7,ut,ez,ezr,q3,q8,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,m8,m7,m6,ut,ez,erz,q3,q8,q0,q2,q5,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,j8]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,ut,erz,q3,q8,q0,q9,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
       ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q8,q0,q2,q1]
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m6,ut,ez,q3,q8,q4,q0,q9,q2,j4]
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,h.b0,x0,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,w1,av,ezr,erz,q3,q8,q7,q2]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩
      ·linarith only[w9,m0,m4,w4,w7,w8,m8,m7,av,ezr,erz,az,q3,q8,q4,q2,j5]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q7,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w4,w7,w8,m8,m7,m6,ut,erz,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,ut,ez,erz,q3,q8,q0,j3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,h.b0,x0,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w4,w7,w8,m2,m8,m7,w1,av,ezr,erz,q3,q8,q7,q2]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩
      ·linarith only[w9,m0,m4,w4,w7,w8,m8,m7,av,ezr,erz,az,q3,q8,q4,q2,j5]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q7,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w4,w7,w8,m8,m7,m6,ut,erz,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,ut,ez,erz,q3,q8,q0,j3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,m4,w7,w8,m2,m8,m7,m6,ut,ez,q3,q8,q4,q0,q9,q2]
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7⟩|⟨q4,j1,j7⟩|⟨q4,j1⟩
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·rcases h.neg hz with q6|⟨q6,q2⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
      ·exfalso;linarith only[w7,ez,kwz,q3,q5]
      ·linarith only[w9,m0,w8,m8,m7,w3,ut,ez,kz,q3,q8,j1,j7,q0,q6,q5]
     ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
      ·exfalso;linarith only[h.q.he.2,w7,q3,q2,q5]
      ·linarith only[w9,m0,h.q.hi,m8,m7,w3,ut,ez,q3,q8,j1,j7,q0,q6,q2,q5]
    ·rcases h.vCases with q6|⟨q6,q2,j4,f9,g6,y0⟩
     ·rcases h.uCases with q5|⟨q5,j5,f1,f5,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
       ·exfalso;linarith only[w7,ez,kwz,q3,q1]
       ·linarith only[w9,m0,w4,m8,x0,m7,w3,ez,q8,q4,j1,j7,q0,q6,q5,q1]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
       ·exfalso;linarith only[w7,ez,kwz,q3,q1]
       ·linarith only[w9,m0,h.q.he.2,m8,m7,w3,uk,ez,q3,q8,j1,j7,q7,q6,q5,f1,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      exfalso;linarith only[q0,g6]
   ·linarith only[w9,m0,m4,w8,m8,w3,um,ut,uv,uk,ez,kwz,q3,q8,j1,j7]
   ·linarith only[w9,m0,m4,w8,m8,m7,w3,um,ut,uv,uk,ez,kwz,q8,q4,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have m0:=h.q.hL;have m3:=h.q.ha;have m4:=h.q.hX;have m7:=h.cz;have m8:=h.bi;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f4⟩|⟨q3,q8,f4⟩|⟨q3,q8⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases h.fix with q4|⟨q4,j1,j7⟩
   ·rcases hf with q0|q0
    ·rcases fee73 with ⟨q6,q2⟩
     ·rcases step53 p (10189) with q5|q5
      ·rcases step53 w (-2566) with q1|q1
       ·exfalso;linarith only[w7,w8,m3,h.q.hK,w1,ie,q5,q1]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j2|j2
        ·linarith only[m0,m4,w7,w8,m3,h.q.hK,m8,m7,w1,ut,cm,ie,q8,q4,q0,q2,q1,j2]
        ·linarith only[m0,m4,w7,w8,m3,h.q.hK,m8,m7,w1,ut,cm,hg,ie,q8,q4,q0,q2,j2]
      ·rcases step53 w (-2566) with q1|q1
       ·rcases h.bucket hg with j2|⟨j2,f3⟩|⟨j2,f3⟩|⟨j2,f3⟩
        ·rcases step53 p (10193) with j9|j9
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f0|f0
          ·linarith only[h.q.hc,m0,m4,w6,w7,m3,h.q.hK,m8,m7,w1,ut,ie,q8,q4,q2,j2,j9,f0]
          ·exfalso;linarith only[w7,w8,ut,lf,q4,q1,j9,f0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f0|f0
          ·linarith only[h.q.hc,m0,m4,w6,w7,m3,h.q.hK,m8,m7,w1,ut,ie,lf,q8,q4,q2,j2,f0]
          ·linarith only[h.q.hc,m0,m4,w6,w7,m8,m7,ut,hg,ie,lf,q8,q4,q0,q2,q1,f0]
        ·linarith only[m0,m4,w6,w7,m3,h.q.hK,m8,m7,w1,ut,ie,lf,q8,q4,q0,q2,j2,f3]
        ·linarith only[m0,m4,w6,w7,m3,h.q.hK,m8,m7,w1,ut,ie,lf,q8,q4,q0,q2,j2,f3]
        ·linarith only[m0,m4,w7,w8,m3,h.q.hK,m8,m7,w1,ut,ie,lf,q8,q4,q0,q2,j2,f3]
       ·rcases h.vCases with j2|⟨j2,f3,y8,o4,o5,y9⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j9|j9
         ·linarith only[m0,m4,w8,h.q.hK,m8,m7,ut,cm,ie,q8,q4,q0,q2,q5,q1,j2,j9]
         ·linarith only[m0,m4,w8,h.q.hK,m8,m7,ut,cm,hg,ie,q8,q4,q0,q2,q5,j2,j9]
        ·linarith only[m0,m4,w8,m8,m7,w1,uk,cm,hg,ie,lf,q8,q4,q0,q2,j2,f3,y9]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[m0,m4,w6,m3,m8,x0,m7,w3,ut,av,cm,hg,ie,q3,q8,q4,q0,q2]
   ·rcases hf with q0|q0
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[m0,m4,w7,w8,m8,m7,w3,w1,um,av,uk,cm,hg,ie,q8,j7,q0,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[m0,m4,w7,w8,m3,m8,x0,m7,w3,av,cm,hg,ie,q3,q8,q4,q0,q2]
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,j4⟩
     ·linarith only[m0,w6,m8,x0,m7,w3,um,ut,uv,cm,hg,ie,q3,q8,q4,q0,j4]
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,m8,x0,m7,w3,um,ut,uv,ie,q3,q8,q4,q0,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,m8,x0,m7,w3,um,ut,uv,ie,q3,q8,q4,q6,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w8,m8,x0,m7,w3,um,ut,uv,ie,q3,q8,q4,q6,q2,f1]
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,j4⟩
     ·linarith only[m0,w6,w7,m3,m8,x0,m7,w3,t9,av,cm,hg,ie,q3,q8,q4,q0,j4]
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,w7,m3,m8,x0,m7,w3,t9,av,ie,q3,q8,q4,q0,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,w7,m3,m8,x0,m7,w3,t9,av,ie,q3,q8,q4,q6,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m4,w6,w7,m3,m8,x0,m7,w3,t9,av,ie,q3,q8,q4,q6,q2,f1]
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[q3,q4]
   ·rcases fee73 with ⟨q0,q7,j3⟩|⟨q0,q7⟩
    ·rcases hf with q6|q6
     ·linarith only[m4,w6,m8,x0,m7,w3,um,ut,uv,cm,hg,ie,q3,f4,j1,j3,q6]
     ·linarith only[m4,w7,m3,m8,x0,m7,w3,t9,av,cm,hg,ie,her,f4,q4,j1,j3,q6]
    ·exfalso;linarith only[q4,q0]
   ·rcases fee73 with ⟨q0,q7,j3⟩|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·linarith only[m0,m4,w6,w7,m8,m7,w1,um,ut,av,cm,ie,gr,her,hw,f4,q4,q7]
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·linarith only[m0,m4,w6,w7,m8,m7,w1,um,ut,av,cm,ie,gr,her,hw,q3,f4,j1]
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·linarith only[m0,m4,w6,w7,m8,m7,w1,um,ut,av,cm,ie,gr,her,hw,q3,q8,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w3:=h.pay.pos;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m3:=h.q.ha;have m7:=h.cz;have m8:=h.bi;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     linarith only[w9,w7,w8,m3,m8,x0,m7,w3,t9,av,hg,ie,hk,hL,hX,wax1,q4,q6,q2]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5⟩:=mixCell
      linarith only[w9,w8,m8,x0,m7,w3,um,ut,uv,hg,ie,hk,hL,hX,wax1,q4,q5,j5]
     ·have q6:=q4
      obtain ⟨q5,j5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4,f9⟩:=mixCell
     linarith only[w9,w7,w8,m3,m8,x0,m7,w3,t9,av,hg,ie,hk,wax1,wax2,wax3,q4,q6,f9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      linarith only[w9,w8,m8,x0,m7,w3,um,ut,uv,hg,ie,hk,wax1,wax2,wax3,q4,q5,f5]
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4,f9⟩:=mixCell
     linarith only[w9,w7,w8,m3,m8,x0,m7,w3,t9,av,hg,ie,hk,wax1,wax2,wax3,q4,q6,f9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      linarith only[w9,w8,m8,x0,m7,w3,um,ut,uv,ie,hk,j0,wax1,wax2,wax3,q4,q0,f5]
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4⟩:=mixCell
     linarith only[w9,h.q.hr,m8,m7,w3,t9,re,un,av,uk,hg,ie,hs,rv,lmu,xmu,wax2,q4,j4]
    ·have q0:=q4
     obtain ⟨q6,q2,j4⟩:=mixCell
     linarith only[w9,m8,m7,w3,re,ut,ur,ue,ie,hk,hs,rv,j0,wax0,wax1,wax2,j4]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·linarith only[w7,w8,m3,m8,x0,m7,w3,t9,av,cm,ie,hk,hL,lmu2,xmu2,j0,y2,y,q4,q0]
    ·linarith only[w7,w8,m3,m8,x0,m7,w3,t9,av,cm,ie,hk,lmu2,xmu2,xmu,j0,y2,y,q4,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q6|q6
     ·linarith only[w7,w8,m3,m8,x0,m7,w3,t9,av,cm,ie,hk,lmu,xmu,j0,y2,y,q4,q0,q6]
     ·linarith only[w8,m8,x0,m7,w3,um,ut,uv,cm,ie,hk,lmu2,xmu2,j0,y2,y,q4,q0,q6]
    ·rcases nu with q6|q6
     ·linarith only[w7,m3,m8,x0,m7,w3,re,ut,av,cm,ie,hk,hs,lmu,xmu,j0,y2,y,q7,q6]
     ·rcases h.bucket hg with q5|⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5⟩
      ·exfalso;linarith only[j0,q5]
      ·linarith only[m8,m7,w3,re,ut,ur,ue,ie,hk,hs,rv,xmu2,j0,y2,y,q0,q7,q6,j5]
      ·linarith only[m8,m7,w3,re,ut,ur,ue,ie,hk,hs,rv,xmu2,y2,y,q0,q7,q6,q5,j5]
      ·linarith only[m8,m7,w3,re,ut,ur,ue,cm,ie,hk,hs,rv,xmu2,y2,y,q0,q7,q6,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m3:=h.q.ha;have m4:=h.q.hX;have m7:=h.cz;have m8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f8⟩|⟨j0,f8⟩|⟨j0,f8⟩
  ·have both73:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[w7,w8,m3,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w7,w8,m3,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·linarith only[w9,m4,w7,w8,h.so,m7,w3,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j7]
   ·rcases fee73 with ⟨q4,j1⟩
    ·linarith only[w9,m0,m4,w7,m3,m8,h.so,m7,w3,t9,av,hg,ie,la,high.eq,wax0,wax1,j1]
   ·rcases fee73 with ⟨q4,j1,j7,j6⟩
    ·linarith only[w9,w7,m3,m8,h.so,m7,w3,t9,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,j6]
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·linarith only[w9,m0,w7,m3,m8,m7,w3,t9,av,hg,ie,la,high.eq,wax0,wax1,wax2,j7,q0]
     ·linarith only[w9,m0,h.q.he.1,h.q.hi,m8,h.so,m7,w3,ut,av,ie,high.eq,j0,wax0,wax1,wax2,j7,q0]
   ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exfalso;linarith only[q4,q0]
     ·rcases fee73 with ⟨q6,q2,j4,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with q5|q5
       ·exfalso;linarith only[w6,w7,w8,m3,hg,lm,q5]
       ·rcases h.uCases with q1|⟨q1,j8,g3,g5,g8⟩
        ·rcases splitGap53 h.modT (by decide) (87) with j2|j2
         ·rcases step53 w (341) with j9|j9
          ·linarith only[w9,m4,h.q.he.1,h.q.hi,m3,m8,m7,un,av,hg,high.eq,wax0,wax1,wax2,q7,j4,j2,j9]
          ·linarith only[w9,m4,w7,m8,m7,w1,ie,lm,high.eq,j0,wax0,wax1,wax2,q7,j4,q1,j2,j9]
         ·rcases step53 a (0) with j9|j9
          ·rcases step53 r (170) with f0|f0
           ·exfalso;linarith only[w7,m3,hg,ie,lm,q5,f0]
           ·linarith only[w9,m4,m8,m7,w1,un,av,ie,high.eq,j0,wax0,wax1,wax2,q7,j4,j2,j9,f0]
          ·rcases splitGap53 h.modT (by decide) (88) with f0|f0
           ·rcases h.vCases with f2|⟨f2,o6,y5,o7,o0,t3⟩
            ·rcases step53 e (0) with f6|f6
             ·linarith only[w9,m4,w7,m8,m7,w1,ie,lm,high.eq,j0,wax0,wax1,wax2,j4,q1,j2,j9,f6]
             ·linarith only[w9,m4,w8,m8,m7,lm,high.eq,j0,wax0,wax1,wax2,q7,j4,q5,q1,f0,f2,f6]
            ·exfalso;linarith only[un,j2,o0]
           ·rcases step53 k (212) with f2|f2
            ·exfalso;linarith only[w7,w8,ie,lm,high.eq,j0,wax0,f2]
            ·rcases h.vCases with f6|⟨f6,t4,t5,t6,o8,t7⟩
             ·linarith only[w9,m4,m8,m7,w1,ie,high.eq,j0,wax0,wax1,wax2,q7,j4,q1,j9,f0,f2,f6]
             ·exfalso;linarith only[un,f0,o8]
        ·rcases splitGap53 h.q.hp (by decide) (85) with j2|j2
         ·exfalso;linarith only[w6,w7,w8,hg,lm,g3,j2]
         ·linarith only[w9,m4,w7,m8,m7,w1,um,ie,lm,high.eq,j0,wax0,wax1,wax2,q7,j4,g3,j2]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exfalso;linarith only[w6,w7,w8,m3,hg,lm,q6]
      ·rcases step53 p (798) with q5|q5
       ·linarith only[w9,m4,w6,w7,w8,m8,m7,ut,high.eq,j0,wax0,wax1,wax2,q4,j1,j6,j3,q5]
       ·rcases h.vCases with q1|⟨q1,j8,g3,g5,g8,g7⟩
        ·rcases step53 a (0) with j2|j2
         ·linarith only[w9,m4,m8,m7,ut,ie,high.eq,j0,wax0,wax1,wax2,q4,j1,j6,j3,q6,q1,j2]
         ·linarith only[w9,m4,w8,m8,m7,ut,high.eq,j0,wax0,wax1,wax2,q4,j1,j7,j3,q5,q1,j2]
        ·linarith only[w9,m4,w8,m8,m7,t9,ie,high.eq,high.w2,j0,wax0,wax1,wax2,j6,j3,q1,j8,g7]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,j4,f9,g6,y0⟩
      ·linarith only[w9,m4,w6,m8,m7,ut,lm,high.eq,high.w5,j0,wax0,wax1,wax2,q4,j1,j6,j3,q6]
      ·exfalso;linarith only[w6,h.q.hi,high.w2,j7,q6,q2]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·linarith only[w9,m4,w7,w8,m8,m7,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q4,j1,j6,j3]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·linarith only[w9,m4,w6,w7,m8,m7,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q4,j1,j6,j3]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases fee73 with ⟨q6,q2⟩
       ·linarith only[w9,m0,m4,w7,w8,m8,m7,w1,av,ie,lm,high.eq,high.w2,j0,wax0,y7,q7,q2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w7,w8,m8,m7,ut,ie,high.eq,high.w2,j0,wax0,y7,q4,j7,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,m8,m7,ut,ie,lm,high.eq,high.w5,j0,wax0,y7,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w7,w8,m8,m7,ut,ie,lm,high.eq,j0,wax0,y7,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,w7,m8,m7,ut,ie,lm,high.eq,j0,wax0,y7,q4,j1,j6,q7]
    ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases fee73 with ⟨q6,q2⟩
       ·linarith only[w9,m0,m4,w7,w8,m8,m7,w1,av,ie,lm,high.eq,high.w2,j0,wax1,ge8,q7,q2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w7,w8,m8,m7,ut,ie,high.eq,high.w2,j0,wax1,ge8,q4,j7,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,m8,m7,ut,ie,lm,high.eq,high.w5,j0,wax1,ge8,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w7,w8,m8,m7,ut,ie,lm,high.eq,j0,wax1,ge8,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m4,w6,w7,m8,m7,ut,ie,lm,high.eq,j0,wax1,ge8,q4,j1,j6,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[m0,m4,w7,w8,m3,m8,m7,w3,t9,av,ie,la,high.eq,high.w2,j0,f8,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[m0,m4,w7,w8,m3,m8,m7,w3,t9,av,ie,la,high.eq,high.w2,j0,f8,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[m0,m4,w7,w8,m3,m8,m7,w3,t9,av,ie,la,high.eq,high.w2,j0,f8,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x232
section ProofsLocalPay71PriceProofG25663x178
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
theorem pay71PriceProofG25663x178:MixRules62 .psi 1024 ⟨20720176419,23332066590,-22217298386,3901136795,14630567735,-18531688529,-3162248264,0,30000000000,30000005000,440542318,659534349,-7894589548,100,787805799,0,0⟩ 790562058:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m2:=h.q.hr;have m3:=h.q.ha;have m6:=h.limit;have m7:=h.cz;have m9:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f4,g4⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩
   ·linarith only[w9,m1,m9,m7,w3,t9,un,ue,ezr,erz,kwz,q3,q8,j6]
   ·linarith only[w9,m1,m9,w3,t9,un,ue,ezr,erz,kwz,q3,q8,j6,f7]
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,m9,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,w4,w7,m2,m3,m9,m7,w1,ez,ezr,erz,q3,q7,q2]
     ·linarith only[w9,m0,w4,w7,m2,m3,m9,w1,ez,ezr,erz,q3,q7,q2,j4]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩|⟨q5,j5,f1⟩
      ·linarith only[w9,m0,w4,w7,m3,m9,m7,av,ez,ezr,erz,q3,q4,q2,j5]
      ·linarith only[w9,m0,w4,w7,m3,m9,av,ez,ezr,erz,q3,q4,q2,j5,f1]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,w6,m1,m9,m7,m6,t9,un,ez,ezr,q3,q4,q7,q2]
     ·linarith only[w9,m0,w6,m1,m9,m6,t9,un,ez,ezr,q3,q4,q7,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·linarith only[w9,m0,w4,w7,m2,m9,m7,ut,erz,q3,q0,j3,q9,q2,q5]
      ·linarith only[w9,m0,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,q5]
      ·linarith only[w9,m0,w7,m2,m9,m7,m6,ut,ezr,erz,q3,q0,q2,q5,j5]
      ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,ut,erz,q3,q0,j3,q2,q5]
      ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q5]
      ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q5]
     ·linarith only[w9,m0,w4,w7,w8,m2,m9,m6,ut,erz,q3,q0,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67 with q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q7,j2]
        ·linarith only[w9,m0,w4,m2,m9,m7,ut,erz,hz.hw,q3,q0,q9,q2,q1,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
        ·linarith only[w9,m0,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q5,f3]
        ·linarith only[w9,m0,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q5,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
       ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q7,j2]
        ·linarith only[w9,m0,w7,m2,m9,m7,ut,erz,q3,q0,q9,q2,q5,j8,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
        ·linarith only[w9,m0,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q5,j2,f3]
        ·linarith only[w9,m0,w8,m2,m9,m7,ut,erz,hz.hw,q3,q0,q9,q2,q5,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
       ·linarith only[w9,m0,w8,m2,m9,m7,ut,erz,hz.hw,q3,q0,q9,q2,q5,q1]
       ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q7,j2]
        ·linarith only[w9,m0,m2,m9,m7,ut,ezr,erz,q3,q0,q9,q2,q5,q1,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
        ·linarith only[w9,m0,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q5,j2,f3]
        ·linarith only[w9,m0,w8,m2,m9,m7,ut,erz,hz.hw,q3,q0,q9,q2,q5,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
       ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q7,j2]
        ·linarith only[w9,m0,w7,m2,m9,m7,ut,erz,q3,q0,q9,q2,q5,q1,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
        ·linarith only[w9,m0,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q5,f3]
        ·linarith only[w9,m0,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q5,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
        ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,j2]
      ·rcases h.zero67 with q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m1,w7,m9,m7,t9,un,ezr,erz,q3,q9,q2,q5,q1]
       ·linarith only[w9,m0,w7,m2,m9,m7,re,ut,erz,q3,q0,q2,q5,q1,j8]
       ·linarith only[w9,m0,w7,m2,m9,m7,re,ut,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,m2,m9,m7,re,ut,ezr,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,m2,m9,m7,ut,erz,q3,q0,j3,q2,q5,q1]
     ·linarith only[w9,m0,w6,m1,w7,m9,m6,t9,un,ezr,erz,q3,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,w7,m2,m9,m7,re,ut,ez,erz,q3,q0,j3,q9,q2]
     ·linarith only[w9,m0,w7,m2,m9,re,ut,ez,erz,q3,q0,j3,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,w4,w7,m2,m9,m7,ut,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,t9,un,ez,ezr,erz,hz.hw,q3,q2,j8]
       ·linarith only[w9,m0,w4,m9,m7,t9,un,ez,ezr,erz,hz.hw,q3,q9,q2,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,t9,un,ez,ezr,erz,hz.hw,q3,q2,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,t9,un,ez,ezr,erz,hz.hw,q3,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,w7,m2,m9,m7,ut,ezr,erz,q3,q0,q9,q2,j5,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,q1,j8]
       ·linarith only[w9,m0,w4,w8,m2,m9,m7,ut,erz,hz.hw,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
      ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m2,m9,m7,re,ut,ezr,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,q1,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,w7,m2,m9,m7,re,ut,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
     ·linarith only[w9,m0,w6,m1,m9,m6,t9,un,ez,ezr,q3,q4,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,w4,w7,m2,m9,m7,ut,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,t9,un,ez,ezr,erz,hz.hw,q3,q2,j8]
       ·linarith only[w9,m0,w4,m9,m7,t9,un,ez,ezr,erz,hz.hw,q3,q9,q2,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,t9,un,ez,ezr,erz,hz.hw,q3,q2,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,t9,un,ez,ezr,erz,hz.hw,q3,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,w7,m2,m9,m7,re,ut,erz,q3,q0,q9,q2,j5,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
      ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m2,m9,m7,re,ut,ezr,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,w7,m2,m9,m7,re,ut,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,m9,m7,m6,ut,ez,ezr,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m9,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q2,q1]
     ·linarith only[w9,m0,w6,m1,m9,m6,t9,un,ez,ezr,q3,q4,q9,q2,j4]
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,m9,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w4,w7,m2,m3,m9,m7,w1,ez,ezr,erz,q3,q7,q2]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩
      ·linarith only[w9,m0,w4,w7,m3,m9,m7,av,ez,ezr,erz,q3,q4,q2,j5]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m9,m7,m6,t9,un,ez,ezr,q3,q4,q7,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,w7,m9,m7,m6,t9,un,ezr,erz,q3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w7,m2,m9,m7,ut,ez,ezr,erz,q3,q0,j3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m9,m7,m6,t9,un,ez,ezr,q3,q4,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m9,m7,m6,t9,un,ez,ezr,q3,q4,q9,q2]
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,m9,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w4,w7,m2,m3,m9,m7,w1,ez,ezr,erz,q3,q7,q2]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩
      ·linarith only[w9,m0,w4,w7,m2,m9,m7,av,ez,ezr,erz,q3,q4,q2,j5]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m9,m7,m6,t9,un,ez,ezr,q3,q4,q7,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w4,w7,w8,m2,m9,m7,m6,ut,erz,q3,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,w7,m9,m7,m6,t9,un,ezr,erz,q3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w7,m2,m9,m7,ut,ez,ezr,erz,q3,q0,j3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m9,m7,m6,t9,un,ez,ezr,q3,q4,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m9,m7,m6,t9,un,ez,ezr,q3,q4,q9,q2]
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7⟩|⟨q4,j1,j7⟩|⟨q4,j1⟩
   ·linarith only[w9,m0,m1,m9,m7,w3,ut,uv,uk,ez,kz,kwz,q3,j7]
   ·linarith only[w9,m0,m1,m9,w3,ut,uv,uk,ez,kz,kwz,q3,j1,j7]
   ·linarith only[w9,m0,m1,m9,m7,w3,ut,uv,uk,ez,kz,kwz,q4,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w7:=h.q.hv.1;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f4⟩|⟨q3,q8,f4⟩|⟨q3,q8⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·linarith only[m0,m1,h.q.hv.2,m9,x0,m7,w3,t9,uv,uk,cm,hg,ie,q4,q7]
   ·rcases fee73 with ⟨q0,q7⟩
    ·linarith only[m0,w4,m1,w7,m3,m9,x0,m7,w3,ut,av,cm,hg,q3,q4,q7]
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,j4⟩
     ·linarith only[m0,m1,m9,x0,m7,w3,um,ut,uv,cm,hg,ie,q3,q4,j4]
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m1,m9,x0,m7,w3,um,ut,uv,ie,q3,q4,q0,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m1,m9,x0,m7,w3,um,ut,uv,ie,q3,q4,q6,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m1,m9,x0,m7,w3,um,ut,uv,ie,q3,q4,q6,q2,f1]
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,j4⟩
     ·linarith only[m0,w4,m1,w7,m3,m9,x0,m7,w3,t9,av,cm,hg,q3,q4,j4]
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,w4,m1,w7,m3,m9,x0,m7,w3,t9,av,q3,q4,q0,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,w4,m1,w7,m3,m9,x0,m7,w3,t9,av,q3,q4,q6,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,w4,m1,w7,m3,m9,x0,m7,w3,t9,av,q3,q4,q6,q2,f1]
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[q3,q4]
   ·rcases fee73 with ⟨q0,q7,j3⟩|⟨q0,q7⟩
    ·linarith only[m1,m9,m7,w3,um,ut,cm,hg,ie,ef,gr,her,q3,j1,j3]
    ·exfalso;linarith only[q4,q0]
   ·rcases fee73 with ⟨q0,q7,j3⟩|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·linarith only[m0,m1,m9,m7,w1,um,ut,uv,av,cm,hg,ie,her,hw,q4,q7]
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·linarith only[m0,m1,m9,m7,w1,um,ut,uv,av,cm,hg,ie,her,hw,q3,j1]
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·linarith only[m0,m1,m9,m7,w1,um,ut,uv,av,cm,hg,ie,her,hw,q3,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w3:=h.pay.pos;have w4:=h.q.he.1;have w7:=h.q.hv.1;have w9:=h.q.hc;have m1:=h.q.hi;have m7:=h.cz;have m9:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     linarith only[w9,w4,m1,w7,h.q.ha,m9,h.so,m7,w3,t9,av,hg,hs,hL,q4,q6,q2]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5⟩:=mixCell
      linarith only[w9,w4,m1,m9,h.so,m7,w3,ut,uv,hg,ie,hs,hL,q4,q5,j5]
     ·have q6:=q4
      obtain ⟨q5,j5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4,f9⟩:=mixCell
     linarith only[w9,w4,m1,w7,h.q.ha,m9,h.so,m7,w3,t9,av,hg,hs,wax1,q4,q6,f9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      linarith only[w9,w4,m1,m9,h.so,m7,w3,ut,uv,hg,ie,hs,wax1,q4,q5,f5]
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4,f9⟩:=mixCell
     linarith only[w9,w4,m1,w7,h.q.ha,m9,h.so,m7,w3,t9,av,hg,hs,wax1,q4,q6,f9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      linarith only[w9,w4,m1,m9,h.so,m7,w3,ut,uv,ie,hs,j0,wax1,q4,q0,f5]
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4⟩:=mixCell
     linarith only[w9,w4,m1,h.q.hr,m9,m7,w3,t9,un,av,uk,hs,rv,lmu,j0,q4,j4]
    ·have q0:=q4
     obtain ⟨q6,q2,j4⟩:=mixCell
     linarith only[w9,w4,m1,m9,m7,w3,t9,uk,ur,ie,hs,rv,j0,wax0,j4]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·linarith only[w4,m1,w7,h.q.ha,m9,h.so,m7,w3,t9,av,cm,hs,hL,lmu2,j0,y2,q4]
   ·linarith only[m1,h.q.hr,m9,m7,w3,t9,uk,ur,cm,ie,hs,rv,lmu2,j0,y2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m7:=h.cz;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f8⟩|⟨j0,f8⟩|⟨j0,f8⟩
  ·have both73:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·linarith only[w9,w7,m9,x0,m7,w3,t9,av,hg,ie,la,hw,high.eq,wax0,wax1,j7]
   ·rcases fee73 with ⟨q4,j1⟩
    ·rcases step53 w (1126) with q0|q0
     ·linarith only[w9,m0,m1,m3,m9,m7,w3,t9,un,av,hg,ie,high.eq,wax0,j1,q0]
     ·rcases h.uCases with q6|⟨q6,q2,j4,f9,g6⟩
      ·linarith only[w9,m0,w4,w7,m9,x0,m7,w3,t9,ie,j0,wax0,j1,q0,q6]
      ·linarith only[w9,m0,w4,m1,m9,x0,m7,w3,um,uv,hg,high.eq,wax0,j1,q2,j4]
   ·rcases fee73 with ⟨q4,j1,j7,j6⟩
    ·linarith only[w9,w4,m1,w7,m9,x0,m7,w3,t9,av,hg,la,high.eq,wax0,wax1,j6]
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·rcases splitGap53 h.q.hp (by decide) (358) with q0|q0
     ·rcases step53 r (716) with q6|q6
      ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,high.eq,wax0,q6]
      ·rcases h.uCases with q5|⟨q5,j5,f1,f5,g9⟩
       ·linarith only[w9,m0,m9,m7,w3,t9,av,yn,ya,hg,la,high.eq,wax0,j7,q0,q6,q5]
       ·exfalso;linarith only[w6,w7,w8,m9,x0,hg,high.eq,wax0,q0,f1]
     ·rcases h.uCases with q6|⟨q6,q2,j4,f9,g6⟩
      ·linarith only[w9,m0,w4,m1,m9,x0,m7,w3,t9,ie,j0,wax0,j7,q0,q6]
      ·rcases step53 r (718) with q5|q5
       ·exfalso;linarith only[w7,m9,x0,hg,ie,high.eq,wax0,q0,j4,q5]
       ·linarith only[w9,m0,w4,m1,m9,x0,m7,w3,uv,j0,wax0,j7,q6,q2,q5]
   ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exfalso;linarith only[q4,q0]
     ·rcases fee73 with ⟨q6,q2,j4,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (343) with q1|q1
        ·rcases step53 r (682) with j2|j2
         ·exfalso;linarith only[w7,w8,m3,hg,ie,lm,j2]
         ·rcases h.vCases with j9|⟨j9,y3,o9,t0,o1,t1⟩
          ·rcases h.uCases with f0|⟨f0,o2,y4,o3,y6⟩
           ·rcases splitGap53 h.modT (by decide) (342) with f2|f2
            ·rcases step53 p (1346) with f6|f6
             ·linarith only[w9,m9,m7,lm,high.eq,j0,wax0,wax1,q7,j4,q5,j2,j9,f0,f2,f6]
             ·rcases step53 k (853) with g0|g0
              ·linarith only[w9,m9,m7,lm,high.eq,j0,wax0,wax1,q7,j4,q5,j2,j9,f0,f6,g0]
              ·linarith only[w9,m1,m3,m9,m7,j0,wax1,q7,q6,j4,q5,j2,j9,f0,f2,g0]
            ·rcases step53 k (853) with f6|f6
             ·linarith only[w9,m9,m7,lm,high.eq,j0,wax0,wax1,q7,j4,q5,q1,j2,j9,f0,f6]
             ·linarith only[w9,m1,m3,m9,m7,j0,wax1,q7,q6,j4,q5,q1,j2,j9,f0,f6]
           ·exfalso;linarith only[w6,w7,w8,hg,lm,q5,y4]
          ·exfalso;linarith only[q4,o1]
        ·rcases step53 r (682) with j2|j2
         ·exfalso;linarith only[w7,w8,m3,hg,ie,lm,j2]
         ·rcases h.vCases with j9|⟨j9,y3,o9,t0,o1,t1⟩
          ·rcases h.uCases with f0|⟨f0,o2,y4,o3,y6⟩
           ·rcases step53 p (1310) with f2|f2
            ·rcases step53 i (0) with f6|f6
             ·exfalso;linarith only[w1,high.eq,high.w5,j0,wax0,q5,j2,f2,f6]
             ·rcases step53 T (1379) with g0|g0
              ·rcases step53 p (1295) with g1|g1
               ·exfalso;linarith only[w7,un,ie,lm,high.eq,j0,wax0,q7,q5,j2,g0,g1]
               ·rcases step53 k (852) with g2|g2
                ·exfalso;linarith only[w7,w8,ie,lm,high.eq,j0,wax0,g2]
                ·exfalso;linarith only[w6,un,high.eq,j0,wax0,q7,q5,f2,f6,g0,g2]
              ·rcases step53 k (852) with g1|g1
               ·exfalso;linarith only[w7,w8,ie,lm,high.eq,j0,wax0,g1]
               ·linarith only[w9,m9,m7,w1,ie,high.eq,j0,wax0,wax1,q7,j4,j2,j9,f0,f6,g1]
            ·rcases step53 i (0) with f6|f6
             ·linarith only[w9,m9,m7,w1,lm,high.eq,j0,wax0,wax1,j4,q5,q1,j2,j9,f0,f6]
             ·linarith only[w9,m9,m7,ie,lm,high.eq,j0,wax0,wax1,j4,q1,j2,j9,f0,f2,f6]
           ·exfalso;linarith only[w6,w7,w8,hg,lm,q5,y4]
          ·exfalso;linarith only[un,q1,o1]
       ·rcases h.uCases with q1|⟨q1,j8,g3,g5,g8⟩
        ·rcases step53 p (1328) with j2|j2
         ·rcases step53 T (1364) with j9|j9
          ·rcases step53 k (853) with f0|f0
           ·exfalso;linarith only[w7,un,ie,lm,high.eq,high.w5,j0,wax0,q7,j2,j9,f0]
           ·linarith only[w9,m9,m7,w1,ie,high.eq,high.w5,j0,wax0,wax1,q7,j4,q1,j2,j9,f0]
          ·rcases step53 k (853) with f0|f0
           ·linarith only[w9,w7,m9,m7,w1,ie,high.eq,high.w5,j0,wax0,wax1,q7,j4,q5,q1,f0]
           ·linarith only[w9,w6,m9,m7,w1,ie,high.eq,j0,wax0,wax1,q7,j4,q5,q1,j2,f0]
         ·rcases step53 k (853) with j9|j9
          ·linarith only[w9,w7,m9,m7,ie,high.eq,high.w5,j0,wax0,wax1,q7,j4,q5,q1,j2,j9]
          ·rcases h.vCases with f0|⟨f0,o2,y4,o3,y6,t8⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f2|f2
            ·linarith only[w9,w4,m1,m9,m7,w1,ay,high.eq,j0,wax0,wax1,q7,j4,q5,q1,f0,f2]
            ·rcases step53 T (1371) with f6|f6
             ·linarith only[w9,w4,m1,m9,m7,high.eq,j0,wax0,wax1,q7,j4,q5,q1,j9,f0,f6]
             ·linarith only[w9,w4,m1,m9,m7,w1,high.eq,j0,wax0,wax1,j4,q5,q1,j9,f0,f6]
           ·exfalso;linarith only[q4,y6]
        ·rcases step53 k (853) with j2|j2
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j9|j9
          ·exfalso;linarith only[w7,ay,ie,lm,high.eq,j0,wax0,q5,j2,j9]
          ·rcases step53 r (684) with f0|f0
           ·exfalso;linarith only[w7,ya,hg,ie,lm,q5,j9,f0]
           ·linarith only[w9,w7,m9,m7,w1,um,ie,high.eq,high.w5,j0,wax0,wax1,q7,j4,j2,f0]
         ·rcases step53 r (684) with j9|j9
          ·exfalso;linarith only[hg,high.eq,wax0,g3,j2,j9]
          ·rcases splitGap53 h.q.hp (by decide) (342) with f0|f0
           ·linarith only[w9,m1,m9,m7,w1,uv,high.eq,j0,wax0,wax1,q7,j4,q1,j2,j9,f0]
           ·linarith only[w9,w4,m1,m9,m7,w1,uv,high.eq,j0,wax0,wax1,q7,j4,q1,j2,f0]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (341) with q6|q6
      ·rcases step53 r (682) with q5|q5
       ·exfalso;linarith only[w7,w8,m3,hg,lm,high.eq,j1,q5]
       ·rcases h.vCases with q1|⟨q1,j8,g3,g5,g8,g7⟩
        ·rcases step53 p (3358) with j2|j2
         ·exfalso;linarith only[w6,w7,w8,high.eq,j0,wax0,j1,j6,q6,j2]
         ·rcases step53 k (853) with j9|j9
          ·linarith only[w9,m9,m7,ut,high.eq,j0,wax0,wax1,q4,j7,j3,q6,q5,q1,j2,j9]
          ·linarith only[w9,m1,m3,m9,m7,ut,j0,wax1,q4,j6,q0,j3,q6,q5,q1,j9]
        ·exfalso;linarith only[w6,w8,hg,high.eq,high.w2,q6,q1,j8]
      ·rcases h.vCases with q5|⟨q5,j5,f1,f5,g9,y1⟩
       ·rcases h.highCash64 high with ⟨q1,j8⟩|q1|⟨q1,j8,g3,g5⟩|⟨q1,j8,g3,g5⟩
        ·exfalso;linarith only[q4,q1]
        ·linarith only[w9,w4,m1,m9,m7,ut,high.eq,j0,wax0,wax1,q4,j6,j3,q6,q5,q1]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j2|j2
         ·exfalso;linarith only[ay,j8,j2]
         ·rcases step53 p (3389) with j9|j9
          ·linarith only[w9,m9,m7,ut,ie,high.eq,j0,wax0,wax1,q4,j1,j3,q6,q5,g5,j9]
          ·linarith only[w9,w4,m1,m9,m7,ut,high.eq,j0,wax0,wax1,q4,j1,j3,q5,j8,j9]
        ·linarith only[w9,m1,m9,m7,ut,high.eq,j0,wax0,wax1,q4,j1,j3,q6,q5,g3,g5]
       ·linarith only[w9,m1,m9,m7,t9,ie,high.eq,j0,wax0,wax1,j6,j3,q6,q5,j5,y1]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,j4,f9,g6,y0⟩
      ·rcases step53 k (853) with q5|q5
       ·exfalso;linarith only[w6,lm,high.eq,j0,wax0,j1,q6,q5]
       ·linarith only[w9,m1,m3,m9,m7,ut,hg,high.eq,wax0,wax1,q4,j7,j6,j3,q6,q5]
      ·exfalso;linarith only[w6,m1,high.w2,j7,q6,q2]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·linarith only[w9,w4,w7,m9,m7,ut,ie,lm,high.eq,j0,wax0,wax1,q4,j1,j6,j3]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·linarith only[w9,w4,w7,m9,m7,ut,ie,lm,high.eq,j0,wax0,wax1,q4,j1,j6,j3]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases fee73 with ⟨q6,q2⟩
       ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
        ·rcases splitGap53 h.modT (by decide) (855) with q1|q1
         ·linarith only[w9,m0,m3,m9,m7,av,ie,lm,high.eq,high.w2,j0,wax0,q7,q2,q5,q1]
         ·linarith only[w9,m0,m3,m9,m7,w1,av,ie,lm,high.eq,high.w2,j0,wax0,q2,q5,q1]
        ·rcases h.uCases with q1|⟨q1,j8,g3,g5,g8⟩
         ·linarith only[w9,m0,w4,m1,m9,m7,w1,ie,lm,high.eq,j0,wax0,q7,q2,q5,q1]
         ·rcases step53 k (1109) with j2|j2
          ·linarith only[w9,m0,w7,m9,m7,w1,um,ie,high.eq,high.w5,j0,wax0,q7,q2,q5,j2]
          ·linarith only[w9,m0,w4,m1,m9,m7,w1,uv,high.eq,j0,eq7,q7,q2,q1,g3,j2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·rcases splitGap53 h.q.hp (by decide) (341) with q6|q6
       ·linarith only[w9,m0,w7,m3,m9,m7,ut,ie,high.eq,high.w2,j0,wax0,q4,j6,q7,q6]
       ·linarith only[w9,m0,m1,m9,m7,ut,ie,high.eq,j0,wax0,q4,j1,j7,j6,q7,q6]
     ·rcases fee73 with ⟨q0,q7⟩
      ·rcases h.vCases with q6|⟨q6,q2,j4,f9,g6,y0⟩
       ·linarith only[w9,m0,m1,m3,m9,m7,ut,lm,high.eq,j0,wax0,q4,j1,j6,q7,q6]
       ·exfalso;linarith only[w6,m1,high.w2,j7,q6,q2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,w7,m9,m7,ut,ie,lm,high.eq,j0,wax0,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,w7,m9,m7,ut,ie,lm,high.eq,j0,wax0,q4,j1,j6,q7]
    ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases fee73 with ⟨q6,q2⟩
       ·linarith only[w9,m0,w4,m1,m9,m7,w1,av,ie,lm,high.eq,high.w2,j0,ge8,q7,q2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,m1,w7,m9,m7,ut,high.eq,high.w2,j0,ge8,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,m1,m9,m7,ut,ie,lm,high.w2,high.w5,j0,ge8,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,w7,m9,m7,ut,ie,lm,high.eq,j0,ge8,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,w7,m9,m7,ut,ie,lm,high.eq,j0,ge8,q4,j1,j6,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[m0,w4,m1,w7,m9,x0,m7,w3,t9,av,la,high.eq,high.w2,j0,f8,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[m0,w4,m1,w7,m9,x0,m7,w3,t9,av,la,high.eq,high.w2,j0,f8,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[m0,w4,m1,w7,m3,m9,x0,m7,w3,t9,av,high.eq,high.w2,j0,f8,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x178
section ProofsLocalPay72PriceProofG25663x227tr0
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
theorem pay72PriceProofG25663x227tr0:MixRules62 .psi 256 ⟨36564243059,32112470245,-39999997000,6762262452,25595252838,-32357514890,-5511116798,0,809583557,32602562655,798098997,1175661408,-13844720202,10,1394503728,0,0⟩ 1377784248:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m2:=h.q.hr;have m6:=h.limit;have m7:=h.cz;have m8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f4,g4⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩
   ·linarith only[w9,m1,h.q.hs,m8,m7,w3,t9,un,ue,ezr,erz,q3,q8,j6]
   ·linarith only[w9,m1,h.q.hs,m8,w3,t9,un,ue,ezr,erz,q3,q8,j6,f7]
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q5|q5
      ·rcases step53 b (0) with q1|q1
       ·linarith only[w9,m0,w4,w7,m2,h.q.ha,m7,w1,ezr,erz,q3,q7,q2,q5,q1]
       ·linarith only[w9,m0,w7,m2,m8,m7,ezr,erz,az,hz.hw,q3,q7,q2,q5,q1]
      ·linarith only[w9,m0,w7,m2,m8,m7,w1,ez,ezr,erz,az,hz.hw,q3,q2,q5]
     ·linarith only[w9,m0,w7,m2,m8,w1,ez,ezr,erz,az,hz.hw,q3,q7,q2,j4]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩|⟨q5,j5,f1⟩
      ·linarith only[w9,m0,w7,m2,m8,m7,ez,ezr,erz,az,hz.hw,q3,q4,q2,j5]
      ·linarith only[w9,m0,w7,m2,m8,ez,ezr,erz,az,hz.hw,q3,q4,q2,j5,f1]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,w6,w7,m8,m7,m6,t9,un,ez,ezr,q3,q4,q7,q2]
     ·linarith only[w9,m0,w6,w7,m8,m6,t9,un,ez,ezr,q3,q4,q7,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·linarith only[w9,m0,w4,w7,m2,m8,m7,ut,erz,q3,q0,j3,q9,q2,q5]
      ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,q5]
      ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,re,ut,erz,q3,q0,q2,j5]
      ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,ut,erz,q3,q0,j3,q2,q5]
      ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q5]
      ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q5]
     ·linarith only[w9,m0,w4,w7,w8,m2,m8,m6,ut,erz,q3,q0,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·rcases h.zero67 with j2|j2|j2|⟨j2,f3⟩|j2|j2|j2
        ·exfalso;linarith only[q0,j2]
        ·exfalso;linarith only[q7,j2]
        ·linarith only[w9,m0,w4,m2,m8,m7,ut,erz,hz.hw,q3,q0,q9,q2,q1,j2]
        ·linarith only[w9,m0,m2,m8,m7,ut,ezr,erz,q3,q0,q9,q2,q5,q1,f3]
        ·linarith only[w9,m0,m2,m8,m7,ut,ezr,erz,q3,q0,q9,q2,q5,q1,j2]
        ·linarith only[w9,m0,m2,m8,m7,ut,ezr,erz,q3,q0,q9,q2,q5,q1,j2]
        ·linarith only[w9,m0,m2,m8,m7,ut,ezr,erz,q3,q0,q9,q2,q5,q1,j2]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q5,q1,j8]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,ut,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
      ·linarith only[w9,m0,w6,m1,w7,m8,m7,t9,un,ezr,erz,q3,q9,q2,q5]
     ·linarith only[w9,m0,w6,w7,m8,m6,t9,un,ez,ezr,erz,q3,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·linarith only[w9,m0,w7,w8,m2,m8,m7,ut,ez,erz,q3,q0,j3,q9,q2]
     ·linarith only[w9,m0,w7,w8,m2,m8,ut,ez,erz,q3,q0,j3,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,ut,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,ut,ez,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,m8,m7,m6,t9,un,ez,ezr,erz,q3,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m2,m8,m7,re,ut,ezr,erz,q3,q0,q2,q5,j5,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
      ·linarith only[w9,m0,w7,w8,m2,m8,m7,ut,erz,hz.hw,q3,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m2,m8,m7,re,ut,ezr,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,ut,erz,hz.hw,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m2,m8,m7,re,ut,ezr,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,m8,m7,m6,ut,ez,ezr,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
     ·linarith only[w9,m0,w6,m1,m8,m6,t9,un,ez,ezr,q3,q4,q9,q2,j4]
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,j4⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,ut,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,ut,ez,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,m8,m7,m6,t9,un,ez,ezr,erz,q3,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m2,m8,m7,re,ut,ezr,erz,q3,q0,q9,q2,j5,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
      ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,ut,erz,q3,q0,q9,q2,q5]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m2,m8,m7,re,ut,ezr,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,erz,hz.hw,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j8⟩|q1|q1|q1
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q7,q1]
       ·linarith only[w9,m0,m2,m8,m7,re,ut,ezr,erz,q3,q0,q9,q2,q5,q1]
       ·linarith only[w9,m0,w4,w7,m8,m7,m6,ut,ez,ezr,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w7,w8,m2,m8,m7,m6,ut,ez,erz,q3,q0,q2,j8]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,ut,erz,q3,q0,q9,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
       ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q2,q1]
     ·linarith only[w9,m0,w6,m1,m8,m6,t9,un,ez,ezr,q3,q4,q9,q2,j4]
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w7,m2,m8,m7,w1,ez,ezr,erz,az,hz.hw,q3,q7,q2]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩
      ·linarith only[w9,m0,w7,m2,m8,m7,ez,ezr,erz,az,hz.hw,q3,q4,q2,j5]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,w7,m8,m7,m6,t9,un,ez,ezr,q3,q4,q7,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,w7,m8,m7,m6,t9,un,ez,ezr,erz,q3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w7,w8,m2,m8,m7,ut,ez,erz,q3,q0,j3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m8,m7,m6,t9,un,ez,ezr,q3,q4,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m8,m7,m6,t9,un,ez,ezr,q3,q4,q9,q2]
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[w4,w7,w8,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w7,m2,m8,m7,w1,ez,ezr,erz,az,hz.hw,q3,q7,q2]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5⟩
      ·linarith only[w9,m0,w7,m2,m8,m7,ez,ezr,erz,az,hz.hw,q3,q4,q2,j5]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,w7,m8,m7,m6,t9,un,ez,ezr,q3,q4,q7,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w4,w7,w8,m2,m8,m7,m6,ut,erz,q3,q0,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,w7,m8,m7,m6,t9,un,ez,ezr,erz,q3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w7,w8,m2,m8,m7,ut,ez,erz,q3,q0,j3,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m8,m7,m6,t9,un,ez,ezr,q3,q4,q9,q2]
    ·rcases fee73 with ⟨q6,q2⟩
     ·linarith only[w9,m0,w6,m1,m8,m7,m6,t9,un,ez,ezr,q3,q4,q9,q2]
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7⟩|⟨q4,j1,j7⟩|⟨q4,j1⟩
   ·linarith only[w9,m0,m1,m8,m7,w3,ut,uv,uk,ez,kz,kwz,q3,j7]
   ·linarith only[w9,m0,m1,m8,w3,ut,uv,uk,ez,kz,kwz,q3,j1,j7]
   ·linarith only[w9,m0,m1,m8,m7,w3,ut,uv,uk,ez,kz,kwz,q4,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m7:=h.cz;have m8:=h.bi;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f4⟩|⟨q3,q8,f4⟩|⟨q3,q8⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·linarith only[m0,m1,w8,m8,m7,w3,t9,w1,uv,av,uk,cm,hg,ie,q4,q7]
   ·rcases fee73 with ⟨q0,q7⟩
    ·linarith only[m0,w4,m1,w7,m3,h.b0,x0,m7,w3,ut,av,cm,hg,q3,q4,q7]
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,j4⟩
     ·linarith only[m0,m1,m8,x0,m7,w3,t9,un,uv,cm,hg,ie,q3,q4,j4]
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m1,m8,x0,m7,w3,t9,un,uv,ie,q3,q4,q0,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m1,m8,x0,m7,w3,t9,un,uv,ie,q3,q4,q6,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,m1,m8,x0,m7,w3,t9,un,uv,ie,q3,q4,q6,q2,f1]
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,j4⟩
     ·linarith only[m0,w4,m1,w7,m3,h.b0,x0,m7,w3,t9,av,cm,hg,q3,q4,j4]
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,w4,m1,w7,m3,h.b0,x0,m7,w3,t9,av,q3,q4,q0,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,w4,m1,w7,m3,h.b0,x0,m7,w3,t9,av,q3,q4,q6,q2,f1]
     ·rcases fee73 with ⟨q5,j5,f1⟩
      ·linarith only[m0,w4,m1,w7,m3,h.b0,x0,m7,w3,t9,av,q3,q4,q6,q2,f1]
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,j1⟩|q4
   ·exfalso;linarith only[q3,q4]
   ·rcases fee73 with ⟨q0,q7,j3⟩|⟨q0,q7⟩
    ·linarith only[m1,m8,x0,m7,w3,ut,uv,cm,hg,ie,gr,her,q4,j1,j3]
    ·exfalso;linarith only[q4,q0]
   ·rcases fee73 with ⟨q0,q7,j3⟩|⟨q0,q7⟩
    ·exfalso;linarith only[q4,q0]
    ·linarith only[m0,m1,w8,m8,m7,t9,w1,uv,av,cm,ie,gr,her,hw,q4,q7]
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·linarith only[m0,m1,w8,m8,m7,t9,w1,uv,av,cm,ie,gr,her,hw,q3,j1]
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·linarith only[m0,m1,w8,m8,m7,t9,w1,uv,av,cm,ie,gr,her,hw,q3,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w3:=h.pay.pos;have w4:=h.q.he.1;have w7:=h.q.hv.1;have w9:=h.q.hc;have m1:=h.q.hi;have m7:=h.cz;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     linarith only[w9,w4,m1,w7,h.q.ha,h.b0,x0,m7,w3,t9,av,hg,hk,hL,q4,q6,q2]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5⟩:=mixCell
      linarith only[w9,m1,h.bi,x0,m7,w3,t9,un,uv,hg,ie,hk,hL,q4,q5,j5]
     ·have q6:=q4
      obtain ⟨q5,j5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4,f9⟩:=mixCell
     linarith only[w9,w4,m1,w7,h.q.ha,h.b0,x0,m7,w3,t9,av,hg,hk,wax1,q4,q6,f9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      linarith only[w9,m1,h.bi,x0,m7,w3,t9,un,uv,hg,ie,hk,wax1,q4,q5,f5]
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4,f9⟩:=mixCell
     linarith only[w9,w4,m1,w7,h.q.ha,h.b0,x0,m7,w3,t9,av,hg,hk,wax1,q4,q6,f9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      linarith only[w9,m1,h.bi,x0,m7,w3,t9,un,uv,ie,hk,j0,wax1,q4,q0,f5]
     ·have q6:=q4
      obtain ⟨q5,j5,f1,f5⟩:=mixCell
      exfalso;linarith only[hg,q7,q5]
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,j4⟩:=mixCell
     linarith only[w9,w4,m1,h.b0,x0,m7,w3,t9,un,av,ur,hk,rv,lmu,j0,q4,j4]
    ·have q0:=q4
     obtain ⟨q6,q2,j4⟩:=mixCell
     linarith only[w9,w4,m1,h.bi,x0,m7,w3,t9,un,ur,hk,rv,j0,wax0,j4]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·linarith only[w4,m1,w7,h.q.ha,x0,m7,w3,t9,av,cm,hk,hs,hL,lmu2,j0,y2,q4]
   ·linarith only[m1,h.bi,x0,m7,w3,ut,uv,ur,cm,ie,hs,rv,lmu2,j0,y2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pole.1;have w1:=h.pay.floor;have w3:=h.pay.pos;have w4:=h.q.he.1;have w6:=h.q.he.2;have w7:=h.q.hv.1;have w8:=h.q.hv.2;have w9:=h.q.hc;have m0:=h.q.hL;have m1:=h.q.hi;have m3:=h.q.ha;have m7:=h.cz;have m8:=h.bi;have m9:=h.b0;have x0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f8⟩|⟨j0,f8⟩|⟨j0,f8⟩
  ·have both73:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·linarith only[w9,w7,m3,m9,x0,m7,w3,t9,av,hg,ie,hw,high.eq,wax0,wax1,j7]
   ·rcases fee73 with ⟨q4,j1⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q6|q6
      ·exfalso;linarith only[w6,w7,w8,m3,m9,x0,hg,high.eq,wax0,q6]
      ·exfalso;linarith only[w7,m3,m9,x0,hg,ie,high.eq,wax0,q0,q6]
     ·rcases h.vCases with q6|⟨q6,q2,j4,f9,g6,y0⟩
      ·rcases h.uCases with q5|⟨q5,j5,f1,f5,g9⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
        ·linarith only[w9,m0,m1,m9,m7,w3,t9,la,high.eq,j0,wax0,j1,q0,q6,q5,q1]
        ·linarith only[w9,m0,w4,m1,m8,x0,m7,w3,t9,j0,wax0,j1,q6,q5,q1]
       ·linarith only[w9,m0,w4,m1,m9,x0,m7,w3,um,hg,high.eq,wax0,j1,q6,j5,f1]
      ·rcases splitGap53 h.q.hp (by decide) (115) with q5|q5
       ·exfalso;linarith only[w6,hg,high.eq,wax0,q2,f9,q5]
       ·linarith only[w9,m0,m1,m8,m7,t9,w1,ie,high.eq,j0,wax0,j1,q6,q2,y0,q5]
   ·rcases fee73 with ⟨q4,j1,j7,j6⟩
    ·linarith only[w9,w4,m1,w7,m3,m9,x0,m7,w3,t9,av,hg,high.eq,wax0,wax1,j6]
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q6|q6
      ·exfalso;linarith only[w7,w8,m3,m9,x0,hg,high.eq,wax0,q6]
      ·rcases step53 i (0) with q5|q5
       ·exfalso;linarith only[w6,w7,m3,m9,hg,la,high.eq,wax0,q0,q5]
       ·linarith only[w9,m0,w8,m3,m8,m7,w3,ut,av,hg,ie,high.eq,wax0,j7,q6,q5]
     ·rcases h.uCases with q6|⟨q6,q2,j4,f9,g6⟩
      ·rcases h.highCash64 high with ⟨q5,j5⟩|q5|⟨q5,j5,f1,f5⟩|⟨q5,j5,f1,f5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
        ·exfalso;linarith only[q6,q5,q1]
        ·linarith only[w9,m0,w4,m1,m8,x0,m7,w3,ie,j0,wax0,j7,q0,q6,q1]
       ·linarith only[w9,m0,w4,m1,m8,m7,w3,t9,ie,high.eq,j0,wax0,j7,q0,q6,q5]
       ·linarith only[w9,m0,m1,m9,x0,m7,w3,t9,uv,hg,ie,high.eq,wax0,j7,q6,j5]
       ·linarith only[w9,m0,w6,w7,w8,m9,x0,m7,t9,w1,hg,high.eq,wax0,j7,q6,f1]
      ·linarith only[w9,m0,w4,m1,m9,x0,m7,w3,um,uv,hg,high.eq,wax0,j7,q2,j4]
   ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exfalso;linarith only[q4,q0]
     ·rcases fee73 with ⟨q6,q2,j4,_⟩
      ·rcases h.vCases with q5|⟨q5,j5,f1,f5,g9,y1⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
        ·rcases splitGap53 h.modT (by decide) (87) with j2|j2
         ·rcases step53 r (170) with j9|j9
          ·exfalso;linarith only[w7,w8,m3,hg,ie,lm,j9]
          ·rcases h.uCases with f0|⟨f0,o2,y4,o3,y6⟩
           ·rcases step53 a (0) with f2|f2
            ·linarith only[w9,m1,m8,m7,high.eq,j0,wax1,q7,q6,j4,q5,q1,j2,j9,f0,f2]
            ·linarith only[w9,m8,m7,lm,high.eq,j0,wax0,wax1,q7,j4,q5,q1,j2,j9,f0,f2]
           ·exfalso;linarith only[w6,w7,w8,hg,lm,q1,y4]
         ·rcases step53 p (283) with j9|j9
          ·rcases step53 r (170) with f0|f0
           ·exfalso;linarith only[w7,w8,m3,hg,ie,lm,f0]
           ·rcases h.uCases with f2|⟨f2,o6,y5,o7,o0⟩
            ·rcases step53 T (355) with f6|f6
             ·rcases splitGap53 h.modT (by decide) (88) with g0|g0
              ·exfalso;linarith only[w7,un,ie,lm,high.eq,j0,wax0,q7,q1,j9,f0,g0]
              ·exfalso;linarith only[un,f6,g0]
             ·rcases step53 k (212) with g0|g0
              ·exfalso;linarith only[w7,w8,ie,lm,high.eq,j0,wax0,g0]
              ·rcases step53 b (0) with g1|g1
               ·rcases step53 i (0) with g2|g2
                ·exfalso;linarith only[w1,high.eq,high.w5,j0,wax0,q1,j9,g0,g2]
                ·linarith only[w9,m7,w1,ie,high.eq,j0,wax0,wax1,q7,j4,q5,f0,f2,g0,g1,g2]
               ·linarith only[w9,m8,m7,w1,high.eq,j0,wax0,wax1,q7,j4,q5,q1,f0,f2,g0,g1]
            ·exfalso;linarith only[w6,w7,w8,hg,lm,q1,y5]
          ·rcases step53 r (170) with f0|f0
           ·exfalso;linarith only[w7,w8,m3,hg,ie,lm,f0]
           ·rcases h.uCases with f2|⟨f2,o6,y5,o7,o0⟩
            ·rcases step53 T (352) with f6|f6
             ·rcases step53 p (286) with g0|g0
              ·rcases step53 b (0) with g1|g1
               ·rcases step53 i (0) with g2|g2
                ·exfalso;linarith only[w1,high.eq,high.w5,j0,wax0,q1,f0,g0,g2]
                ·linarith only[w9,m7,ie,lm,high.eq,j0,wax0,wax1,j4,q5,j2,j9,f0,f2,g1,g2]
               ·rcases step53 k (212) with g2|g2
                ·exfalso;linarith only[w7,w8,ie,lm,high.eq,j0,wax0,g2]
                ·exfalso;linarith only[w6,m8,un,high.eq,j0,wax0,q7,q1,f6,g0,g1,g2]
              ·rcases step53 b (0) with g1|g1
               ·rcases step53 i (0) with g2|g2
                ·linarith only[w9,m7,w1,lm,high.eq,j0,wax0,wax1,j4,q5,q1,j2,f0,f2,g1,g2]
                ·linarith only[w9,m7,ie,lm,high.eq,j0,wax0,wax1,j4,q5,j2,f0,f2,g0,g1,g2]
               ·linarith only[w9,m8,m7,lm,high.eq,j0,wax0,wax1,j4,q5,q1,j2,f0,f2,g0,g1]
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with g1|g1
               ·linarith only[w9,m7,w1,lm,high.eq,j0,wax0,wax1,j4,q5,q1,f0,f2,f6,g0,g1]
               ·linarith only[w9,m7,ie,lm,high.eq,j0,wax0,wax1,j4,q5,j9,f0,f2,f6,g0,g1]
              ·rcases step53 k (212) with g1|g1
               ·exfalso;linarith only[w7,w8,ie,lm,high.eq,j0,wax0,g1]
               ·linarith only[w9,m8,m7,high.eq,j0,wax0,wax1,q7,j4,q5,q1,j9,f0,f2,g0,g1]
            ·exfalso;linarith only[w6,w7,w8,hg,lm,q1,y5]
        ·rcases h.uCases with j2|⟨j2,f3,y8,o4,o5⟩
         ·rcases step53 p (304) with j9|j9
          ·rcases step53 T (340) with f0|f0
           ·rcases step53 k (213) with f2|f2
            ·exfalso;linarith only[w7,un,ie,lm,high.eq,high.w5,j0,wax0,q7,j9,f0,f2]
            ·linarith only[w9,m8,m7,w1,ie,high.eq,j0,wax0,wax1,q7,j4,q5,j2,j9,f0,f2]
           ·rcases step53 k (213) with f2|f2
            ·linarith only[w9,w7,m8,m7,w1,ie,high.eq,high.w5,j0,wax0,wax1,q7,j4,q1,j2,f2]
            ·linarith only[w9,m8,m7,w1,ie,high.eq,j0,wax0,wax1,q7,j4,q5,q1,j2,j9,f2]
          ·rcases step53 k (213) with f0|f0
           ·linarith only[w9,w7,m8,m7,ie,high.eq,high.w5,j0,wax0,wax1,q7,j4,q1,j2,j9,f0]
           ·linarith only[w9,w4,m1,m8,m7,w1,high.eq,j0,wax0,wax1,q7,j4,q5,q1,j2,f0]
         ·rcases step53 k (213) with j9|j9
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f0|f0
           ·exfalso;linarith only[w7,ay,ie,lm,high.eq,j0,wax0,q1,j9,f0]
           ·rcases step53 r (172) with f2|f2
            ·exfalso;linarith only[w7,ya,hg,ie,lm,q1,f0,f2]
            ·linarith only[w9,m8,m7,w1,um,ie,high.eq,high.w5,j0,wax0,wax1,q7,j4,q5,j9,f2]
          ·linarith only[w9,w4,m1,m8,m7,w1,um,high.eq,j0,wax0,wax1,q7,j4,q5,y8,j9]
       ·exfalso;linarith only[q4,g9]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exfalso;linarith only[w6,w7,w8,m3,hg,lm,q6]
      ·rcases step53 r (170) with q5|q5
       ·exfalso;linarith only[m3,hg,high.eq,j1,q6,q5]
       ·rcases h.vCases with q1|⟨q1,j8,g3,g5,g8,g7⟩
        ·rcases step53 p (825) with j2|j2
         ·rcases splitGap53 h.q.hp (by decide) (85) with j9|j9
          ·rcases step53 p (798) with f0|f0
           ·exfalso;linarith only[w6,w7,w8,high.eq,j0,wax0,j1,j6,j9,f0]
           ·rcases step53 k (213) with f2|f2
            ·linarith only[w9,m8,m7,ut,high.eq,j0,wax0,wax1,q4,j7,j3,q5,q1,j9,f0,f2]
            ·linarith only[w9,w6,m3,m8,m7,ut,j0,wax1,q4,j6,q0,j3,q1,j2,j9,f2]
          ·linarith only[w9,w4,m1,m8,m7,ut,high.eq,j0,wax0,wax1,q4,j1,j6,j3,q1,j9]
         ·rcases splitGap53 h.q.hp (by decide) (85) with j9|j9
          ·linarith only[w9,m8,m7,ut,high.eq,j0,wax0,wax1,q4,j7,j6,j3,q5,q1,j2,j9]
          ·linarith only[w9,w4,m1,m8,m7,ut,high.eq,j0,wax0,wax1,q4,j1,j3,q1,j2,j9]
        ·linarith only[w9,w8,m8,m7,t9,ie,high.eq,high.w2,j0,wax0,wax1,j6,j3,q1,j8,g7]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,j4,f9,g6,y0⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with q1|q1
        ·rcases step53 k (213) with j2|j2
         ·exfalso;linarith only[lm,high.eq,j0,wax0,j1,q6,q1,j2]
         ·linarith only[w9,w6,m1,m3,m7,ut,high.eq,j0,wax0,wax1,q4,j6,j3,q6,q5,j2]
        ·exfalso;linarith only[w6,j1,q6,q1]
       ·exfalso;linarith only[w6,m8,j1,q6,q5]
      ·exfalso;linarith only[w6,m1,high.w2,j7,q6,q2]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·linarith only[w9,w4,w7,m8,m7,ut,ie,lm,high.eq,j0,wax0,wax1,q4,j1,j6,j3]
    ·rcases fee73 with ⟨q0,q7,j3,_⟩
     ·linarith only[w9,w4,w7,m8,m7,ut,ie,lm,high.eq,j0,wax0,wax1,q4,j1,j6,j3]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases fee73 with ⟨q6,q2⟩
       ·linarith only[w9,m0,m1,m8,m7,w1,uv,av,ie,lm,high.eq,high.w2,j0,wax0,q7,q2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w7,w8,m8,m7,ut,ie,high.eq,high.w2,j0,wax0,q4,j7,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w6,w8,m8,m7,ut,lm,high.eq,high.w2,high.w5,j0,wax0,q4,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,w7,m8,m7,ut,ie,lm,high.eq,j0,wax0,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,w7,m8,m7,ut,ie,lm,high.eq,j0,wax0,q4,j1,j6,q7]
    ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,f7⟩|⟨q4,j1,j7,j6,f7⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases fee73 with ⟨q6,q2⟩
       ·linarith only[w9,m0,m1,m8,m7,w1,uv,av,ie,lm,high.eq,high.w2,j0,ge8,q7,q2]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w7,w8,m8,m7,ut,high.eq,high.w2,j0,ge8,q4,j1,j7,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w6,w8,m8,m7,ut,lm,high.eq,high.w2,high.w5,j0,ge8,q4,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,w7,m8,m7,ut,ie,lm,high.eq,j0,ge8,q4,j1,j6,q7]
     ·rcases fee73 with ⟨q0,q7⟩
      ·linarith only[w9,m0,w4,w7,m8,m7,ut,ie,lm,high.eq,j0,ge8,q4,j1,j6,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q4|⟨q4,j1⟩|q4
   ·linarith only[m0,w4,m1,w7,m3,m9,x0,m7,w3,t9,av,high.eq,j0,f8,y2,q4]
   ·linarith only[w4,m1,w7,m3,m9,x0,m7,w3,t9,av,high.eq,j0,f8,y2,q4,j1]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9⟩|⟨q0,q7,j3,q9,t2⟩|⟨q0,q7,j3,q9,t2⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exfalso;linarith only[q0,q6]
     ·linarith only[m0,m1,m8,m7,w1,uv,av,ie,lm,high.eq,high.w2,j0,f8,y2,q4,q2]
    ·linarith only[m0,w6,w7,w8,m8,m7,ut,high.eq,high.w2,j0,f8,y2,q4,q0,q7,q9]
    ·rcases h.vCases with q6|⟨q6,q2,j4,f9,g6,y0⟩
     ·linarith only[m0,w6,m3,m8,m7,ut,lm,high.eq,j0,f8,y2,q4,q0,q7,q9,q6]
     ·exfalso;linarith only[w6,m1,high.w2,j3,q6,q2]
    ·linarith only[m0,w4,w7,m8,m7,ut,ie,lm,high.eq,j0,f8,y2,q4,q0,q7,q9]
    ·linarith only[m0,w4,w7,m8,m7,ut,ie,lm,high.eq,j0,f8,y2,q4,q0,q7,q9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q4|⟨q4,j1,j7⟩|q4
   ·linarith only[m0,w4,m1,w7,m3,m9,x0,m7,w3,t9,av,high.eq,j0,f8,y2,q4]
   ·linarith only[w4,m1,x0,m7,w3,t9,un,av,lm,high.eq,high.w2,j0,f8,y2,q4,j1]
   ·linarith only[m0,w8,m3,m8,m7,t9,w1,av,ie,lm,high.eq,high.w2,j0,f8,y2,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[m0,w4,m1,w7,m3,m8,x0,m7,w3,t9,av,high.eq,high.w2,j0,f8,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x227tr0
