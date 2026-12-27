import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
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
theorem G32Psi73psidx199a0n0sb:JRulesB72 .d .psi 32 ⟨252900877832491084316772912384,249183397749545406349107223488,-303315981219392908547689716096,93317197810486051936406521560,153751004296356962464006989480,-247068202106843014400413511040,-48554788632850584598731440040,0,3540296542947641661149092123,152546153221209221201929000320,3983946707302903676137317120,-49799333841286295951716464000,-95353116623355293992902566670,3451056785449803787339402268,9712854669490296038081580780,0,1148131620740520575924985942⟩ 7694752226454904109541895012 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have w9:=h.q.hr;have m3:=h.limit;have m4:=h.cz;have m5:=h.bi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 32≤z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ ∧ -4*32≤yW) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f7,g2⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3,g4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q0,q2,re,erz,ezr,w6,m5,w8,t9,w3,m4,q3,g2,f3,bzero]
    ·linarith only[q2,re,erz,ezr,w6,m5,w8,t9,bone,un,m4,q3,g2,f3,q0]
   ·linarith only[bone,q2,re,erz,ezr,w6,m5,w8,t9,w3,q3,g2,g4,bzero,f3]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4⟩|⟨q5,q4,j3⟩
   ·rcases h.fix with q0|⟨q0,q9,j6⟩
    ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w3,m7,m3,w4,w6,m6,j2,t9,q0,ut,m4,w7,q3,q4,q1,bzero,q2]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f1⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[q6,j2]
       ·linarith only[j5,ezr,w3,erz,w6,m5,hz.hw,j8,q0,un,m4,w7,q3,q4,q6,bzero,q2]
       ·linarith only[q6,erz,w4,w6,m5,hz.hw,w0,w9,q0,ut,m4,w7,q3,q4,m3,bzero,q2]
       ·linarith only[m3,w4,w3,w6,m5,ezr,erz,f1,q0,w9,m4,w7,q3,q4,w0,bzero,q2]
       ·linarith only[q6,w4,w3,ezr,erz,w6,m5,w0,j8,q0,ut,m4,w7,q3,q4,bzero,q2]
       ·linarith only[q6,w3,ezr,m3,w6,m5,w0,erz,q0,un,m4,w7,q3,q4,w4,bzero,q2]
       ·linarith only[q6,w3,ezr,m3,w6,m5,w0,erz,q0,un,m4,w7,q3,q4,w4,bzero,q2]
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·rcases h.alignedZero73 q8 j2 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,w9,w3,q1,w6,m5,ezr,erz,q0,un,m4,w7,q3,q4,j1,bzero,q2]
         ·linarith only[j1,hz.hw,m3,w9,ut,w6,m5,w4,erz,q0,m4,w7,q3,q4,w0,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[j5,erz,w3,w9,w6,m5,ezr,q1,q0,un,m4,w7,q3,q4,j1,bzero,q2]
         ·linarith only[m3,f8,w4,re,w6,m5,erz,w3,q0,ut,m4,w7,q3,q4,w9,bzero,q2]
        ·linarith only[j5,q7,re,w9,w6,m5,erz,w3,q0,ut,m4,w7,q3,q4,w4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[erz,w9,w3,q1,w6,m5,ezr,j5,q0,un,m4,w7,q3,q4,j1,bzero,q2]
         ·linarith only[j1,w0,w3,w9,w6,m5,erz,m3,q0,ut,m4,w7,q3,q4,w4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[erz,w3,j5,w9,w6,m5,ezr,q1,q0,un,m4,w7,q3,q4,j1,bzero,q2]
         ·linarith only[j1,w0,m3,w9,w6,m5,erz,w3,q0,ut,m4,w7,q3,q4,w4,bzero,q2]
       ·linarith only[j5,q6,ez,q1,w6,m5,w4,j8,q0,ut,m4,w7,q3,q4,erz,bzero,q2]
      ·linarith only[j5,w4,ez,w3,w6,m5,erz,j8,q0,ut,m4,w7,q3,q4,w9,bzero,q2]
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
        ·rcases h.alignedZero73 q8 j2 with ⟨j1,alignedPay⟩|⟨⟨j1,f8⟩,alignedPay⟩|⟨j1,alignedPay⟩|⟨j1,alignedPay⟩|⟨j1,alignedPay⟩
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,re,f2,w6,m5,ezr,q7,q1,q0,m4,w7,q3,q4,w9,bzero,q2]
          ·linarith only[m3,f2,w0,w3,w6,m5,q0,w9,erz,ut,m4,w7,q3,q4,w4,bzero,q2]
         ·rcases alignedPay with f2|⟨f2,g0⟩
          ·linarith only[j5,f2,q1,erz,w3,w6,m5,ezr,q0,un,m4,w7,q3,q4,w9,bzero,q2]
          ·linarith only[erz,w4,m3,w0,w6,m5,ezr,g0,q0,w3,m4,w7,q3,q4,w9,bzero,q2]
         ·linarith only[j5,j1,w3,hz.hw,w6,m5,erz,w4,w9,q0,ut,m4,w7,q3,q4,bzero,q2]
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,w3,w9,w6,m5,ezr,q1,q0,un,m4,w7,q3,q4,f2,bzero,q2]
          ·linarith only[f2,hz.hw,ez,w3,w6,m5,erz,m3,w9,q0,ut,m4,w7,q3,q4,bzero,q2]
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,q0,un,w6,m5,w3,q1,ezr,w9,m4,w7,q3,q4,f2,bzero,q2]
          ·linarith only[f2,hz.hw,w3,w6,m5,erz,m3,w9,q0,ut,m4,w7,q3,q4,ez,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         exfalso;linarith only[vw,w0,q1,q7,vr,j8,w4,q2]
       ·linarith only[j5,ez,w4,q1,w6,m5,erz,q6,j8,q0,ut,m4,w7,q3,q4,bzero,q2]
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
        ·rcases h.alignedZero73 q8 j2 with ⟨j1,alignedPay⟩|⟨⟨j1,f8⟩,alignedPay⟩|⟨j1,alignedPay⟩|⟨j1,alignedPay⟩|⟨j1,alignedPay⟩
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,f2,q7,w6,m5,q0,re,q1,ezr,m4,w7,q3,q4,w9,bzero,q2]
          ·linarith only[m3,f2,ut,w6,m5,q0,w9,erz,w3,w0,m4,w7,q3,q4,w4,bzero,q2]
         ·rcases alignedPay with f2|⟨f2,g0⟩
          ·linarith only[j5,erz,w9,re,w6,m5,ezr,q1,q0,un,m4,w7,q3,q4,f2,bzero,q2]
          ·linarith only[g0,w9,m3,w0,w6,m5,ezr,w4,q0,w3,m4,w7,q3,q4,erz,bzero,q2]
         ·linarith only[j5,j1,ez,w6,m5,erz,w3,w9,q0,ut,m4,w7,q3,q4,hz.hw,bzero,q2]
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,w3,w9,w6,m5,ezr,q1,q0,un,m4,w7,q3,q4,f2,bzero,q2]
          ·linarith only[m3,f2,ez,w6,m5,erz,w3,w9,q0,ut,m4,w7,q3,q4,hz.hw,bzero,q2]
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,w3,w9,w6,m5,ezr,q1,q0,un,m4,w7,q3,q4,f2,bzero,q2]
          ·linarith only[m3,f2,ez,w6,m5,erz,w3,w9,q0,ut,m4,w7,q3,q4,hz.hw,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         exfalso;linarith only[w0,q1,q7,vr,vw,j8,w4,q2]
       ·linarith only[j5,ez,w4,q1,w6,m5,erz,q6,j8,q0,ut,m4,w7,q3,q4,bzero,q2]
     ·exfalso;linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[q1,m3,ez,ezr,q0,w6,m5,j2,un,w1,m4,w7,q3,q4,w8,bzero,q2]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f1⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·linarith only[j5,ezr,w3,erz,w6,m5,hz.hw,j8,q0,un,m4,w7,q3,q4,q6,bzero,q2]
       ·linarith only[q6,erz,w4,w6,m5,hz.hw,w0,w9,q0,ut,m4,w7,q3,q4,m3,bzero,q2]
       ·linarith only[q6,w3,erz,w6,m5,ezr,m3,f1,q0,w9,m4,w7,q3,q4,w4,bzero,q2]
       ·linarith only[q6,w4,w3,ezr,erz,w6,m5,w0,j8,q0,ut,m4,w7,q3,q4,bzero,q2]
       ·linarith only[q6,w4,w9,w6,m5,w0,erz,w3,ezr,q0,m4,w7,q3,q4,m3,bzero,q2]
       ·linarith only[q6,q0,ezr,m3,w4,w6,m5,w0,erz,w9,m4,w7,q3,q4,w3,bzero,q2]
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·rcases h.alignedZero73 q8 j2 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,w9,w0,erz,w6,m5,ezr,q7,q0,w3,m4,w7,q3,q4,j1,bzero,q2]
         ·linarith only[j1,erz,w9,ez,w6,m5,w0,w3,q0,ut,m4,w7,q3,q4,m3,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[j5,f4,w0,w9,w6,m5,ezr,erz,q0,w3,m4,w7,q3,q4,j1,bzero,q2]
         ·linarith only[m3,f8,erz,ez,w6,m5,w0,w9,w3,q0,m4,w7,q3,q4,ut,bzero,q2]
        ·linarith only[j5,q7,w0,erz,w6,m5,w3,w4,ezr,q0,m4,w7,q3,q4,w9,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,w0,erz,w6,m5,ezr,j5,q0,w3,m4,w7,q3,q4,j1,bzero,q2]
         ·linarith only[j1,erz,w0,w4,w6,m5,ut,m3,w3,q0,m4,w7,q3,q4,w9,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w0,j5,w9,w6,m5,ezr,erz,q0,w3,m4,w7,q3,q4,j1,bzero,q2]
         ·linarith only[j1,w0,m3,erz,w6,m5,ut,w4,w3,q0,m4,w7,q3,q4,w9,bzero,q2]
       ·linarith only[j5,q6,w3,erz,w6,m5,w8,q0,w1,re,m4,w7,q3,q4,ezr,bzero,q2]
      ·linarith only[j5,w4,ez,w3,w6,m5,erz,j8,q0,ut,m4,w7,q3,q4,w9,bzero,q2]
      ·rcases h.alignedZero73 q8 j2 with ⟨q6,alignedPay⟩|⟨⟨q6,f1⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[j5,hz.hw,ut,w0,w6,m5,q6,w9,q0,erz,m4,w7,q3,q4,q7,bzero,q2]
        ·linarith only[m3,q7,w9,w3,w0,w6,m5,w4,erz,q0,ut,m4,w7,q3,q4,bzero,q2]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[q7,f1,w9,q6,erz,w6,m5,ezr,q0,w3,m4,w7,q3,q4,w0,bzero,q2]
        ·linarith only[w4,f4,m3,w9,erz,w6,m5,ezr,q0,w3,m4,w7,q3,q4,w0,bzero,q2]
       ·linarith only[j5,q6,w3,hz.hw,w6,m5,erz,w4,w9,q0,ut,m4,w7,q3,q4,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[j5,q6,w0,w9,w6,m5,ezr,erz,q0,w3,m4,w7,q3,q4,q7,bzero,q2]
        ·linarith only[q7,hz.hw,ez,w3,w6,m5,erz,m3,w9,q0,ut,m4,w7,q3,q4,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[j5,q6,q0,w3,w6,m5,w0,erz,ezr,w9,m4,w7,q3,q4,q7,bzero,q2]
        ·linarith only[q7,hz.hw,w3,w6,m5,erz,m3,w9,q0,ut,m4,w7,q3,q4,ez,bzero,q2]
      ·rcases h.alignedZero73 q8 j2 with ⟨q6,alignedPay⟩|⟨⟨q6,f1⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[j5,hz.hw,ut,w0,w6,m5,q6,w9,q0,erz,m4,w7,q3,q4,q7,bzero,q2]
        ·linarith only[m3,q7,w9,w3,w0,w6,m5,w4,erz,q0,ut,m4,w7,q3,q4,bzero,q2]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[j5,f1,w9,w0,w6,m5,ezr,erz,q0,w3,m4,w7,q3,q4,q7,bzero,q2]
        ·linarith only[f4,m3,w9,w0,w6,m5,ezr,erz,q0,w3,m4,w7,q3,q4,w4,bzero,q2]
       ·linarith only[j5,q6,ez,w6,m5,erz,w3,w9,q0,ut,m4,w7,q3,q4,hz.hw,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[j5,q6,w0,w9,w6,m5,ezr,erz,q0,w3,m4,w7,q3,q4,q7,bzero,q2]
        ·linarith only[m3,q7,ez,w6,m5,erz,w3,w9,q0,ut,m4,w7,q3,q4,hz.hw,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[j5,q6,w0,w9,w6,m5,ezr,erz,q0,w3,m4,w7,q3,q4,q7,bzero,q2]
        ·linarith only[m3,q7,ez,w6,m5,erz,w3,w9,q0,ut,m4,w7,q3,q4,hz.hw,bzero,q2]
    ·linarith only[j6,hz.hw,re,az,ez,w6,m5,bone,ezr,t9,erz,w3,m4,w7,q3,q4,q2]
   ·linarith only[q4,w9,ezr,erz,h.pay.floor,w6,m5,av,re,bone,w3,t9,w7,q3,j3,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4⟩
   ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
    ·linarith only[w3,ez,az,hz.hw,w6,m5,q0,w4,t9,um,bone,m4,w7,q3,q4,bzero,q2]
    ·linarith only[q9,hz.hw,ez,az,w9,w6,m5,erz,w3,bone,ezr,m4,w7,q3,q4,h.pay.floor,q2]
    ·rcases h.fix with q1|⟨q1,j4,f0⟩
     ·linarith only[q0,w9,ez,az,hz.hw,w6,m5,erz,w3,q1,ut,m4,w7,q3,q4,bzero,q2]
     ·linarith only[f0,hz.hw,ez,az,w9,w6,m5,erz,w3,bone,m4,w7,q3,q4,ezr,q0,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4⟩
   ·linarith only[rb,hz.hw,ez,ezr,w6,m5,w3,erz,um,bone,m4,w7,q3,q4,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·rcases cashZ with q0|q0|⟨q0,q9,j6⟩|⟨q0,q9⟩|q0
    ·linarith only[q0,m7,kz,kwz,ez,w6,m6,w8,uk,t9,bone,w7,q3,j3,bzero,q2]
    ·exfalso;linarith only[q5,q0]
    ·exfalso;linarith only[q5,q0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
     ·exfalso;linarith only[q1,w3,kwz,ez,q2]
     ·linarith only[m7,uv,q1,ez,w6,m6,w8,t9,bone,m4,w7,q3,j3,uk,q2,bzero]
    ·exfalso;linarith only[q0,q2]
   ·linarith only[q4,m7,kz,kwz,ez,w6,m6,w8,uk,t9,bone,w7,q3,j3,bzero,q2]
   ·rcases cashZ with q0|q0|⟨q0,q9,j6⟩|⟨q0,q9⟩|q0
    ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
     ·exfalso;linarith only[kwz,q1,w3,ez,q5]
     ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
       ·rcases h.fix with q7|⟨q7,f4,g6⟩
        ·rcases splitMultiple53 hb0 (by decide) (-3) with j1|j1
         ·linarith only[w1,q0,q7,w6,m5,w8,h.q.hK,t9,ut,q8,kwz,w7,q3,q4,bzero,j1]
         ·rcases h.zeros60 with ⟨f2,g0⟩|⟨f2,g0⟩|⟨f2,g0,o1,o3⟩|⟨f2,g0,o1,o3⟩|⟨f2,g0,o1,o3⟩|⟨f2,g0,o1,o3⟩|⟨f2,g0,o1,o3⟩
          ·exfalso;linarith only[f2,q7]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y4|y4
           ·linarith only[q7,ay,q0,q8,w6,m6,m7,w8,t9,g0,ut,q1,w7,q3,q4,y4,bzero,j1]
           ·rcases step53 k (0) with g1|g1
            ·linarith only[m7,g1,q0,w3,w6,m6,q1,ez,t9,q7,ut,w7,q3,q4,bzero,j1]
            ·linarith only[ez,q0,w8,w6,m5,g1,q8,t9,q7,ut,q1,w7,q3,q4,bzero,q5]
          ·linarith only[w8,w1,q0,w6,m6,o1,m7,t9,q7,ut,g0,w7,q3,q4,q8,bzero,q5]
          ·linarith only[o3,m7,ez,q0,w6,m6,o1,w1,q7,ut,g0,w7,q3,q4,w8,bzero,q5]
          ·linarith only[w8,w1,q0,w6,m6,o1,m7,t9,q7,ut,g0,w7,q3,q4,q8,bzero,q5]
          ·linarith only[w1,m7,q0,w6,m6,o3,w8,o1,q7,ut,g0,w7,q3,q4,ez,bzero,q5]
          ·linarith only[w1,m7,o1,q0,w6,m6,o3,ez,q7,ut,g0,w7,q3,q4,w8,bzero,q5]
        ·linarith only[q7,q1,q0,q8,w6,m5,av,g6,w1,q6,uk,w7,q3,q4,ez,bzero,q5]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with q7|q7
        ·linarith only[q6,bone,w1,q0,w6,m5,uk,t9,w8,q8,kwz,w7,q3,q4,h.q.hK,q7]
        ·rcases h.uCases with j1|⟨j1,f8,o4,o6,o5⟩
         ·rcases step53 k (0) with f2|f2
          ·linarith only[f2,j1,q0,ez,w6,m6,q6,q7,t9,bone,m7,q1,w7,q3,q4,w3]
          ·linarith only[j1,q0,w1,w6,m5,f2,q6,t9,w8,bone,q1,w7,q3,q4,q8,q5]
         ·linarith only[q6,w1,q1,q0,um,w6,m5,o5,t9,q8,w7,q3,q4,bone,w8,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       linarith only[ut,ez,q0,w8,w6,m5,kz,t9,g5,q8,q1,w7,q3,q4,bzero,q5]
    ·linarith only[w1,ez,kwz,w6,m5,w8,uk,t9,bone,m4,w7,q3,q4,kz,bzero,q0]
    ·linarith only[w1,ez,kwz,w6,m5,w8,uk,t9,bone,m4,w7,q3,j6,kz,q5,bzero]
    ·exfalso;linarith only[q0,q5]
    ·exfalso;linarith only[q0,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.floor;have t9:=h.pay.pos;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m4:=h.cz;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f7⟩|⟨q2,q3,f7⟩|⟨q2,q3⟩
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·rcases hf with q0|q0
    ·linarith only[uk,q0,w1,w8,m7,w6,m6,w4,t9,bone,m4,w7,q3,q4,h.q.hK,bzero,hg]
    ·linarith only[q2,q0,w1,m7,m0,w6,m6,w8,w3,t9,av,bone,m4,w7,q3,q4,bzero,hg]
   ·rcases hf with q0|q0
    ·linarith only[m7,q5,w1,w4,w6,m6,q0,t9,uv,bone,m4,w7,q3,j3,w3,bzero,hg]
    ·linarith only[m7,q2,w1,w3,w8,w6,m6,av,q0,t9,bone,un,m4,w7,q3,j3,bzero,hg]
   ·exfalso;linarith only[q2,q5]
   ·exfalso;linarith only[q2,q5]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q2,q5]
   ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
    ·rcases hf with q1|q1
     ·linarith only[m7,q2,w4,q0,w6,m6,w1,q1,t9,bone,m4,w7,q3,j3,um,bzero,hg]
     ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
      ·rcases step53 k (14) with q6|q6
       ·rcases step53 i (0) with q7|q7
        ·exfalso;linarith only[m7,q2,q6,m0,q7,m6,w3,q1,hg]
        ·linarith only[q2,m7,w1,m0,q7,w6,m6,w3,q1,t9,av,q8,m4,w7,q3,j3,bzero,hg]
       ·linarith only[q6,q2,w1,w8,w6,m6,av,q1,t9,q8,q0,m4,w7,q3,j3,m7,bzero,hg]
      ·rcases step53 k (14) with q6|q6
       ·rcases step53 i (0) with q7|q7
        ·exfalso;linarith only[q2,q6,m0,m6,w3,q1,q7,m7,hg]
        ·linarith only[av,q2,m7,q8,m0,q7,w6,m6,w3,q1,t9,bone,w1,m4,w7,q3,j3,hg]
       ·linarith only[q6,q2,w1,q8,m0,av,w6,h.bi,q0,q1,t9,w8,bone,m4,w7,q3,j3,hg]
    ·rcases hf with q1|q1
     ·linarith only[m7,q2,w4,ut,w6,m6,w1,q1,t9,uv,f6,m4,w7,q3,j3,bzero,hg]
     ·linarith only[m7,q2,w1,w8,ut,w6,m6,q9,q1,t9,q0,f6,m4,w7,q3,j3,bzero,hg]
   ·exfalso;linarith only[q2,q5]
   ·exfalso;linarith only[q2,q5]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q5,q2]
   ·exfalso;linarith only[q4,q2]
   ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
    ·rcases hf with q1|q1
     ·linarith only[t9,m7,q1,w1,q0,w6,m6,hg,w4,bone,m4,q4,f7,j3,um,bzero,q2]
     ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
      ·rcases h.uCases with q6|⟨q6,f1,f9,g3,y1⟩
       ·linarith only[t9,her,q1,q2,q6,w8,ef,m6,q0,cm,q8,av,m4,q4,f7,j3,bzero,m7]
       ·rcases splitGap53 h.q.hp (by decide) (16) with q7|q7
        ·exfalso;linarith only[q1,f9,hw,hg,w1,q7]
        ·linarith only[cm,q1,w1,f9,q7,m7,m6,q0,w8,um,q8,m4,q4,f7,j3,t9,bzero,q5]
      ·linarith only[q8,her,q1,q2,m0,w8,ef,m6,q0,cm,bone,t9,av,m4,q4,f7,j3,m7]
    ·rcases hf with q1|q1
     ·linarith only[t9,m7,q1,w1,w6,m6,ut,hg,w4,uv,f6,m4,q4,f7,j3,bzero,q2]
     ·linarith only[ut,m7,q1,t9,q9,w8,w6,m6,q5,hg,q0,f6,m4,q4,f7,j3,bzero,w1]
   ·linarith only[hw,t8,ie,w1,t9,gr,h.bi,av,cm,w8,uv,bone,m4,w7,f7,q4,bzero,q5]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q5,q2]
   ·exfalso;linarith only[q4,q2]
   ·exfalso;linarith only[q5,q2]
   ·linarith only[hw,t8,ie,av,w1,t9,gr,h.bi,bone,cm,uv,w8,m4,w7,f7,q4,bzero,q2]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q5,q2]
   ·exfalso;linarith only[q4,q2]
   ·exfalso;linarith only[q5,q2]
   ·linarith only[hw,t8,ie,av,w1,t9,gr,h.bi,uv,cm,w8,bone,m4,w7,q3,q4,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w8:=h.q.hi;have m0:=h.q.ha;have m4:=h.cz;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q5,q4⟩:=mixCell
    rcases nu with q0|q0
    ·have q1:=q0
     linarith only[hk,w8,m7,m0,q0,w6,m6,w1,w3,t9,av,bone,m4,q5,wax1,q4,lmu,bzero,hg]
    ·have q1:=q0
     linarith only[m7,hk,w4,q0,w6,m6,w1,t9,uv,bone,m4,q5,wax1,q4,lmu,w3,bzero,hg]
   ·obtain ⟨q5,q4,j3,f3⟩:=mixCell
    rcases nu with q0|q0
    ·have q1:=q0
     linarith only[hk,w8,m7,m0,w6,m6,w1,w3,t9,av,bone,m4,wax3,q5,hg,f3,q1,bzero,wax1]
    ·have q1:=q0
     linarith only[m7,hk,w4,w6,m6,w1,t9,uv,bone,m4,wax3,q5,hg,f3,w3,q1,bzero,wax1]
   ·obtain ⟨q5,q4,j3,f3⟩:=mixCell
    rcases nu with q0|q0
    ·have q1:=q0
     linarith only[hk,w8,m7,m0,q5,w6,m6,w1,w3,t9,av,bone,m4,hg,q0,f3,lmu,bzero,wax3]
    ·have q1:=q0
     linarith only[m7,hk,w4,q5,w6,m6,w1,t9,uv,bone,m4,hg,q0,f3,lmu,w3,bzero,wax3]
   ·obtain ⟨q5,q4,j3⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,w8,m7,rv,q0,j0,m6,w1,un,t9,av,bone,m4,re,cm,j3,lmu,bzero,wax2]
    ·have q1:=q0
     have q8:=q0
     obtain ⟨q6,f1,f9⟩:=jetCell
     rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
     ·rcases splitGap53 h.modT (by decide) (0) with j1|j1
      ·linarith only[uk,hk,q7,j0,h.bi,h.q.hK,w8,t9,j1,m4,j3,wax0,h.q.hr,ue,cm,bzero,wax2]
      ·linarith only[hk,h.q.hs,h.q.he.1,j1,q7,j0,h.bi,w8,t9,bone,ur,m4,j3,wax0,re,cm,wax2]
     ·have vr:=hv q7
      linarith only[m7,hk,j0,m6,w8,w1,t9,uv,y0,m4,j3,wax0,rv,q7,cm,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q5|q5
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·linarith only[hk,w8,m7,m0,q5,w3,m6,w1,cm,t9,av,bone,m4,y2,y,hL,lmu3,q1,q0,bzero,j0]
     ·linarith only[cm,hk,q1,m0,q5,m7,m6,w3,w1,lmu,bone,m4,y,w8,lmu3,t9,y2,av,q0,bzero,j0]
    ·rcases nu with q1|q1
     ·linarith only[cm,hk,re,q0,w3,q5,m7,m6,un,w1,bone,m4,y2,lmu3,w8,y,t9,av,q1,bzero,j0]
     ·linarith only[cm,hk,w8,q0,rv,q5,m7,m6,un,w1,bone,m4,y2,re,y,t9,q1,av,lmu3,bzero,j0]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·linarith only[cm,hk,q5,m0,q0,m7,m6,w3,w1,lmu3,bone,m4,w8,lmu2,y,y2,q1,av,t9,bzero,j0]
     ·linarith only[cm,hk,q5,m0,q0,m7,m6,w3,w1,lmu3,bone,m4,y,w8,lmu2,t9,y2,av,q1,bzero,j0]
    ·rcases nu with q1|q1
     ·linarith only[cm,hk,re,w3,q1,m7,m6,un,w1,bone,m4,y2,lmu,w8,y,t9,av,q0,bzero,j0]
     ·linarith only[m7,hk,w4,q5,w1,m6,cm,t9,ue,bone,m4,y2,rv,y,lmu3,q1,uv,q0,bzero,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m4:=h.cz;have m5:=h.bi;have m6:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5⟩
  ·have fresh73:4*(k-r+w)≤2*32 ∨ 4*(k-r+w)=3*32 ∧ -3*32≤yW ∨ 4*32≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j0) (mainY j0) (mainJ j0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·obtain ⟨q5,q4,j3⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (31) with q1|q1
     ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,h.b0,hg,q1,h.q.hv.2,wax0]
     ·rcases h.uCases with q8|⟨q8,j2,j8,j5,g5⟩
      ·linarith only[h.b0,h.so,q0,cm,q1,j0,h.q.he.2,h.q.hv.1,h.pay.pos,q8,hw,h.cz,wax1,wax2,j3,bzero,wax0]
      ·exfalso;linarith only[h.so,h.b0,h.q.hv.2,j8,high.eq,hg,h.q.hv.1,hw,wax0]
    ·rcases step53 r (31) with q1|q1
     ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.ha,h.b0,hg,h.q.hv.2,h.so,q1,wax0]
     ·linarith only[q0,h.b0,bone,av,cm,q1,j0,h.q.he.2,h.q.hv.1,h.pay.pos,hw,h.cz,wax1,wax2,j3,high.eq,h.so,wax0]
   ·obtain ⟨q5,q4⟩:=mixCell
    rcases fresh73 with q0|⟨q0,q9⟩|q0
    ·exfalso;linarith only[q0,wax0]
    ·obtain ⟨q1,j4⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases splitGap53 h.q.hp (by decide) (13) with q6|q6
      ·exfalso;linarith only[q6,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
      ·rcases h.uCases with q7|⟨q7,f4,g6,g8,y0⟩
       ·rcases h.vCases with j1|⟨j1,f8,o4,o6,o5,t1⟩
        ·linarith only[h.pay.pos,la,high.eq,j1,q7,q6,h.q.hc,h.b0,h.so,hg,av,q8,h.cz,h.q.hL,wax1,q9,wax0,bzero]
        ·linarith only[h.q.he.2,h.so,high.eq,h.pay.pos,f8,h.q.hi,h.q.hc,h.b0,j1,hg,q7,q8,h.cz,h.q.hL,wax1,q9,wax0,bzero]
       ·linarith only[h.pay.pos,h.so,high.eq,h.q.hi,g6,h.b0,h.q.hc,wax0,h.q.he.2,uv,h.q.hv.1,q8,h.cz,h.q.hL,wax1,q9,hg,bzero]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q6|q6
      ·exfalso;linarith only[high.eq,h.q.he.2,h.q.ha,h.so,h.b0,hg,h.q.hv.2,q6,wax0,h.q.hv.1]
      ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
       ·linarith only[q8,la,high.eq,q7,h.q.ha,q6,h.q.hc,h.b0,bone,h.so,hg,av,h.pay.pos,h.cz,h.q.hL,wax1,q9,wax0]
       ·exfalso;linarith only[q8,y0,un]
    ·exfalso;linarith only[wax0,q0]
   ·obtain ⟨q5,q4,j3,f3⟩:=mixCell
    linarith only[av,high.eq,h.b0,h.so,la,h.q.hv.2,h.q.hc,h.q.he.2,h.pay.pos,hg,bone,h.q.hv.1,h.cz,wax1,wax3,f3,bzero,wax0]
   ·obtain ⟨q5,q4,j3⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,q1,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
     ·rcases h.uCases with q8|⟨q8,j2,j8,j5,g5⟩
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases step53 k (20) with q7|q7
        ·linarith only[ie,h.q.hv.1,q7,h.b0,j0,h.so,h.pay.pos,cm,q1,q8,q0,h.cz,h.q.hL,wax2,j3,bzero,wax0]
        ·rcases step53 r (22) with j1|j1
         ·exfalso;linarith only[hg,high.eq,q7,h.q.ha,j1,wax0]
         ·linarith only[h.q.hi,q1,q8,j1,j0,h.b0,q6,cm,h.pay.pos,h.so,q0,h.cz,h.q.hL,wax2,j3,bzero,wax0]
       ·linarith only[high.eq,h.so,h.pay.pos,f1,q6,h.q.hc,h.q.hi,h.b0,hg,h.q.he.2,q8,q0,h.cz,h.q.hL,wax2,j3,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
       ·exfalso;linarith only[h.so,high.eq,h.b0,h.q.he.2,j8,q6,h.q.hv.1,hg,h.q.hv.2,wax0]
       ·linarith only[h.so,q6,high.eq,j8,j0,h.b0,uv,h.pay.pos,h.q.hi,h.q.hv.1,q0,h.cz,h.q.hL,wax2,j3,cm,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·exfalso;linarith only[q1,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,h.q.hv.2,h.q.hv.1,wax0]
     ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
      ·rcases step53 k (20) with q6|q6
       ·linarith only[ie,high.eq,bone,q6,h.b0,j0,q0,h.pay.pos,cm,q1,av,h.so,h.cz,h.q.hL,wax2,j3,h.q.hv.1,wax0]
       ·rcases step53 r (22) with q7|q7
        ·exfalso;linarith only[high.eq,q6,h.q.ha,hg,q7,wax0]
        ·rcases h.uCases with j1|⟨j1,f8,o4,o6,o5⟩
         ·linarith only[q0,h.q.hi,q1,h.so,q7,j0,h.b0,q8,cm,h.pay.pos,j1,bone,h.cz,h.q.hL,wax2,j3,wax0]
         ·linarith only[q0,high.eq,h.q.hi,h.so,o4,h.q.hv.1,h.q.hc,h.b0,h.pay.pos,hg,um,h.cz,h.q.hL,wax2,j3,bone,h.q.he.2,wax0]
      ·exfalso;linarith only[q0,g5,un]
   ·obtain ⟨q5,q4,j3,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
    ·rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7,g7⟩|⟨q1,j4,f0,j7,g7⟩
     ·linarith only[j4,high.w2,h.q.hv.2,q0,lm,j0,h.bi,ie,bone,h.pay.pos,cm,av,h.cz,wax1,wax2,j3,high.eq,wax0]
     ·rcases step53 p (53) with q8|q8
      ·linarith only[j7,h.q.hv.1,h.q.hv.2,j4,h.q.he.2,high.eq,j0,h.bi,cm,q1,ut,h.cz,wax1,wax2,j3,q8,bzero,wax0]
      ·rcases step53 b (0) with q6|q6
       ·linarith only[j7,av,lm,q0,high.eq,j0,q6,cm,q8,f0,q1,un,h.cz,wax1,wax2,j3,bzero,wax0]
       ·linarith only[lm,h.bi,h.q.hv.2,q6,h.q.ha,high.eq,j0,cm,q8,h.q.he.2,av,q1,h.cz,wax1,wax2,j3,bzero,wax0]
     ·linarith only[j7,high.eq,cm,h.q.ha,j0,h.bi,h.q.he.2,j4,lm,q1,ut,h.cz,wax1,wax2,j3,q0,bzero,wax0]
     ·linarith only[j7,h.q.hv.1,j4,high.eq,ie,j0,h.bi,lm,cm,h.q.he.2,q1,ut,h.cz,wax1,wax2,j3,bzero,wax0]
     ·linarith only[j7,h.q.hv.1,cm,h.q.he.2,high.eq,j0,h.bi,ie,j4,lm,q1,ut,h.cz,wax1,wax2,j3,bzero,wax0]
    ·rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7,g7⟩|⟨q1,j4,f0,j7,g7⟩
     ·exfalso;linarith only[q1,f6]
     ·linarith only[j7,q0,high.w2,h.q.hi,high.eq,j0,h.bi,cm,h.q.he.2,uv,f6,h.cz,wax1,wax2,j3,q9,bzero,wax0]
     ·exfalso;linarith only[high.w2,h.q.hi,q0,h.q.he.2,f0,q9]
     ·exfalso;linarith only[q0,ie,j4,high.w2,q9]
     ·exfalso;linarith only[q0,j4,ie,high.w2,q9]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q5,q4⟩:=mixCell
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩|⟨q0,q9,j6,j9,f6⟩
     ·linarith only[q9,high.w2,h.q.hv.2,h.pay.floor,ie,j0,h.bi,lm,cm,bone,av,h.cz,h.q.hL,y7,q4,uv,high.eq,wax0]
     ·linarith only[j9,h.q.hv.1,h.q.he.2,high.eq,lm,q9,j0,h.bi,cm,q0,ut,h.cz,h.q.hL,y7,q4,high.w2,bzero,wax0]
     ·linarith only[j9,h.q.hv.2,cm,high.w5,high.w2,j0,h.bi,h.q.he.2,ut,uv,q0,h.cz,h.q.hL,y7,q4,high.eq,bzero,wax0]
     ·linarith only[j9,h.q.hv.1,cm,high.eq,ie,q9,j0,h.bi,h.q.he.2,lm,q0,ut,h.cz,h.q.hL,y7,q4,bzero,wax0]
     ·linarith only[j9,cm,h.q.he.2,q9,high.eq,j0,h.bi,h.q.hv.1,lm,q0,ut,h.cz,h.q.hL,y7,q4,ie,bzero,wax0]
    ·obtain ⟨q5,q4⟩:=mixCell
     linarith only[ge8,h.pay.floor,h.q.he.2,lm,bone,high.eq,j0,h.bi,av,cm,high.w2,h.q.hv.2,h.cz,h.q.hL,wax1,q4,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q5|⟨q5,q4,j3,f3,g4,o9⟩
   ·rcases hb2 j0 with q0|⟨q0,q9⟩|q0
    ·linarith only[w3,high.eq,la,f5,m0,q0,m6,w1,h.so,t9,av,bone,m4,w7,y,y2,bzero,j0]
    ·linarith only[la,w4,w3,f5,high.eq,h.so,m6,t9,j0,w1,av,bone,m4,q9,y,y2,bzero,q0]
    ·rcases h.fix with q1|⟨q1,j4,f0⟩
     ·rcases h.mains60 high with ⟨q8,j2⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5,g5⟩|⟨q8,j2,j8,j5,g5⟩
      ·exfalso;linarith only[q8,q1]
      ·rcases splitGap53 h.q.hp (by decide) (20) with q6|q6
       ·exfalso;linarith only[w1,w4,m0,q6,j0,lm,w3]
       ·rcases step53 r (42) with q7|q7
        ·exfalso;linarith only[high.eq,j2,m0,q6,q7,j0]
        ·rcases step53 e (0) with j1|j1
         ·linarith only[j5,high.eq,q7,f5,j2,j0,w8,m5,j1,ie,q1,ut,m4,w7,y,y2,bzero,q0]
         ·rcases step53 k (45) with f2|f2
          ·linarith only[high.eq,q7,f5,w4,j1,f2,m5,j0,j8,t9,q1,ut,m4,w7,y,y2,bzero,q0]
          ·linarith only[j5,high.eq,m0,f5,w8,j0,q5,m5,f2,w1,q1,ut,m4,w7,y,y2,bzero,j8]
      ·rcases step53 b (0) with q6|q6
       ·rcases step53 i (0) with q7|q7
        ·rcases step53 k (45) with j1|j1
         ·exfalso;linarith only[high.eq,j0,lm,q7,q5,j2,j1,q0]
         ·rcases step53 r (42) with f2|f2
          ·exfalso;linarith only[j0,j2,high.w2,lm,high.eq,m0,f2,q7]
          ·rcases step53 p (29) with y4|y4
           ·rcases step53 a (0) with g1|g1
            ·exfalso;linarith only[j5,j0,q5,g1,high.eq,j1,f2,w1,y4,q7]
            ·linarith only[j5,f5,j0,g1,high.eq,j1,m5,q5,w1,lm,q1,ut,m4,w7,y,y2,w8,bzero]
           ·rcases step53 w (85) with g1|g1
            ·linarith only[j5,f5,j0,m0,g1,high.eq,m5,q5,w8,j1,av,q1,m4,w7,y,y2,bzero,w1]
            ·linarith only[j1,f5,j0,w8,high.eq,y4,m5,q5,w1,g1,q1,ut,m4,w7,y,y2,bzero,lm]
        ·exfalso;linarith only[q7,q5,w1,j2]
       ·exfalso;linarith only[m5,w1,q5,q6,j2]
      ·linarith only[j5,w3,j0,w4,ie,lm,m5,f5,high.eq,q1,ut,m4,w7,y,y2,j2,bzero,q0]
      ·linarith only[j5,f5,high.eq,j0,lm,w3,m5,ie,j2,w1,q1,ut,m4,w7,y,y2,bzero,q0]
     ·rcases h.cash67 with q8|⟨q8,j2⟩
      ·exfalso;linarith only[q1,q8]
      ·linarith only[f0,f5,bone,ie,high.eq,q5,m5,j0,j2,lm,high.w2,av,m4,w7,y,y2,q1,q0]
   ·rcases hb2 j0 with q0|⟨q0,q9⟩|q0
    ·linarith only[high.eq,q5,f5,w8,q4,q0,m6,h.so,ut,t9,g4,w1,m4,w7,y,y2,bzero,j0]
    ·linarith only[h.so,w1,t9,f5,high.eq,q4,ut,m6,j0,w8,q5,g4,m4,q9,y,y2,bzero,q0]
    ·linarith only[q0,h.pay.floor,w4,f5,high.eq,m5,w1,j0,high.w2,uv,g4,m4,w7,y,y2,q4,bzero,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q5|⟨q5,q4,j3⟩|q5
   ·linarith only[w3,f5,la,q5,m0,high.eq,m6,w1,h.so,t9,av,bone,m4,w7,y,y2,bzero,j0]
   ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
    ·rcases h.uCases with q1|⟨q1,j4,f0,j7,g7⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
      ·linarith only[t9,j0,lm,q1,q0,high.eq,la,m6,w1,cm,av,q8,m4,q4,y,y2,bzero,q5]
      ·linarith only[q8,j0,lm,q0,m0,high.eq,la,m6,bone,cm,av,t9,m4,q4,y,y2,w1,q5]
     ·linarith only[f5,w8,f0,high.eq,h.so,t9,w3,j0,m6,bone,um,m4,q4,y,y2,w1,bzero,q5]
    ·linarith only[ut,j0,w8,t9,high.eq,high.w2,m5,w1,cm,q0,f6,m4,q4,y,y2,q9,bzero,q5]
   ·linarith only[q5,j0,uv,lm,w1,high.eq,h.pay.floor,m5,av,cm,high.w2,bone,m4,w7,y,y2,w4,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q5|⟨q5,q4,j3,f3,g4,o9⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[av,high.eq,la,w8,f5,lm,m6,w1,h.so,t9,q0,q5,m4,w7,y,y2,bzero,j0]
    ·linarith only[av,high.eq,la,q0,high.w2,f5,lm,m6,w1,q5,t9,bone,un,m4,w7,y,y2,j0]
   ·linarith only[la,high.eq,w1,w8,high.w2,f5,m6,q5,ut,t9,g4,m4,w7,y,y2,av,bzero,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G32Psi73skipdx253a0n0sb:JRulesB72 .d .skip 32 ⟨19779792746827712,19779792746827712,-31779240162999296,4938044940671904,13882016473216096,-18820061413888000,-5084922728576096,0,1563099981541322,16082249907073792,439854687232000,-4398546872320000,-6210408175518208,0,248365466077728,161238271749552,516510402951426⟩ 0 42318934697903:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w0:=h.q.he.1;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have w9:=h.q.hr;have m1:=h.q.hX;have m3:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f7,g2⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3,g4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,erz,ezr,w6,w8,t9,q0,w3,q3,f7,g2,f3,bzero]
    ·linarith only[q2,re,erz,ezr,w6,w8,t9,bone,un,q3,f7,g2,f3,q0]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,erz,ezr,w6,w8,t9,q0,w3,q3,f7,g2,g4,bzero]
    ·linarith only[q2,re,erz,ezr,w6,w8,t9,bone,un,q0,q3,f7,g2,g4]
  ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q5,q4⟩|⟨q5,q4,j3⟩
   ·rcases h.fix with q0|⟨q0,q9,j6⟩
    ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w3,h.so,m3,w4,w6,h.b0,j2,t9,q0,ut,w7,m1,q3,q1,q4,bzero,q2]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f1⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[q6,j2]
       ·linarith only[j5,ezr,w0,erz,w6,hz.hw,j8,q0,un,w7,m1,q3,q6,q4,bzero,q2]
       ·linarith only[q6,erz,w4,w6,hz.hw,w0,q0,ut,w7,m1,q3,m3,q4,bzero,q2]
       ·linarith only[m3,w4,w3,w6,ezr,erz,f1,q0,w7,m1,q3,w0,q4,bzero,q2]
       ·linarith only[q6,w4,w3,ezr,erz,w6,w0,j8,q0,ut,w7,m1,q3,q4,bzero,q2]
       ·linarith only[q6,erz,ezr,m3,w6,w0,w3,q0,w7,m1,q3,w4,q4,bzero,q2]
       ·linarith only[q6,erz,ezr,m3,w6,w0,w3,q0,w7,m1,q3,w4,q4,bzero,q2]
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[j1,q0]
         ·exfalso;linarith only[j2,j1]
         ·linarith only[j5,w9,q0,w6,ezr,erz,un,q1,w3,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[j1,hz.hw,m3,ut,w6,w4,q0,erz,w7,m1,q3,w0,q4,bzero,q2]
         ·linarith only[m3,f8,w4,w0,w6,w3,erz,q0,ut,w7,m1,q3,w9,q4,bzero,q2]
         ·linarith only[j1,w0,j5,w9,w6,w3,erz,q0,ut,w7,m1,q3,w4,q4,bzero,q2]
         ·linarith only[j1,w0,erz,w9,w6,w3,m3,q0,ut,w7,m1,q3,w4,q4,bzero,q2]
         ·linarith only[j1,w0,m3,w9,w6,w3,erz,q0,ut,w7,m1,q3,w4,q4,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         exfalso;linarith only[vr,w0,q1,j8,q7,w4,vw,q2]
       ·linarith only[j5,q6,ez,q1,w6,w4,j8,q0,ut,w7,m1,q3,erz,q4,bzero,q2]
      ·linarith only[j5,w4,ez,w3,w6,erz,j8,q0,ut,w7,m1,q3,w9,q4,bzero,q2]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.alignedZero73 q8 j2 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,erz,re,j1,w6,ezr,q6,q1,q0,w7,m1,q3,w9,q4,bzero,q2]
         ·linarith only[j1,w0,w3,m3,w6,q0,erz,ut,w7,m1,q3,w4,q4,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[j5,j1,q1,erz,w3,w6,ezr,q0,un,w7,m1,q3,w9,q4,bzero,q2]
         ·linarith only[erz,w4,m3,w0,w6,ezr,f8,q0,w3,w7,m1,q3,q4,bzero,q2]
        ·linarith only[j5,q7,w0,hz.hw,w6,erz,w4,w9,q0,ut,w7,m1,q3,q4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,erz,w3,w9,w6,ezr,q1,q0,un,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[j1,hz.hw,w0,w4,w6,erz,m3,w9,q0,ut,w7,m1,q3,q4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,erz,q0,un,w6,w3,q1,ezr,w9,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[j1,hz.hw,w4,w6,erz,m3,w9,q0,ut,w7,m1,q3,w0,q4,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        exfalso;linarith only[vw,w0,q1,q6,vr,j8,w4,q2]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.zero66 with q7|q7|q7|q7
        ·exfalso;linarith only[q7,q0]
        ·exfalso;linarith only[j2,q7]
        ·rcases h.alignedZero73 q8 j2 with ⟨j1,alignedPay⟩|⟨⟨j1,f8⟩,alignedPay⟩|⟨j1,alignedPay⟩|⟨j1,alignedPay⟩|⟨j1,alignedPay⟩
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,f2,q6,w6,q0,re,q1,ezr,w7,m1,q3,w9,q4,bzero,q2]
          ·linarith only[f2,ut,m3,w6,q0,erz,w3,w0,w7,m1,q3,w4,q4,bzero,q2]
         ·rcases alignedPay with f2|⟨f2,g0⟩
          ·linarith only[j5,erz,w9,re,w6,ezr,q1,q0,un,w7,m1,q3,f2,q4,bzero,q2]
          ·linarith only[g0,m3,w0,w6,ezr,w4,q0,w3,w7,m1,q3,erz,q4,bzero,q2]
         ·linarith only[j5,j1,w0,w6,erz,w4,w9,q0,ut,w7,m1,q3,hz.hw,q4,bzero,q2]
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,w3,w9,w6,ezr,q1,q0,un,w7,m1,q3,f2,q4,bzero,q2]
          ·linarith only[m3,f2,w0,w6,erz,w4,w9,q0,ut,w7,m1,q3,hz.hw,q4,bzero,q2]
         ·rcases alignedPay with f2|f2
          ·linarith only[j5,erz,w3,w9,w6,ezr,q1,q0,un,w7,m1,q3,f2,q4,bzero,q2]
          ·linarith only[m3,f2,w0,w6,erz,w4,w9,q0,ut,w7,m1,q3,hz.hw,q4,bzero,q2]
        ·linarith only[j5,ez,erz,q1,w6,q6,q7,j8,q0,ut,w7,m1,q3,q4,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        exfalso;linarith only[w0,q1,q6,vr,vw,j8,w4,q2]
     ·exfalso;linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[q1,m3,ez,ezr,w4,w6,j2,q0,w7,m1,q3,w8,q4,bzero,q2]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f1⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·linarith only[j5,ezr,w0,erz,w6,hz.hw,j8,q0,un,w7,m1,q3,q6,q4,bzero,q2]
       ·linarith only[q6,erz,w4,w6,hz.hw,w0,q0,ut,w7,m1,q3,m3,q4,bzero,q2]
       ·linarith only[q6,un,w4,w6,ezr,m3,f1,q0,erz,w7,m1,q3,w0,q4,bzero,q2]
       ·linarith only[q6,w4,w3,ezr,erz,w6,w0,j8,q0,ut,w7,m1,q3,q4,bzero,q2]
       ·linarith only[q6,w4,w6,w0,erz,w3,ezr,q0,w7,m1,q3,m3,q4,bzero,q2]
       ·linarith only[q6,w4,ezr,m3,w6,w0,erz,q0,w7,m1,q3,w3,q4,bzero,q2]
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[j1,q0]
         ·exfalso;linarith only[j2,j1]
         ·rcases h.zero67 with f2|f2|f2|⟨f2,g0⟩|f2|f2|f2
          ·exfalso;linarith only[f2,q0]
          ·exfalso;linarith only[f2,j2]
          ·linarith only[j5,w9,w0,erz,w6,ezr,f2,q0,w3,w7,m1,q3,j1,q4,bzero,q2]
          ·linarith only[j5,g0,w0,w9,w6,ezr,erz,q0,un,w7,m1,q3,j1,q4,bzero,q2]
          ·linarith only[j5,f2,w0,w9,w6,ezr,erz,q0,un,w7,m1,q3,j1,q4,bzero,q2]
          ·linarith only[f2,w9,w0,erz,w6,ezr,j5,q0,un,w7,m1,q3,j1,q4,bzero,q2]
          ·linarith only[f2,w0,j5,w9,w6,ezr,erz,q0,un,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[j1,w3,w0,w6,erz,m3,q0,ut,w7,m1,q3,w4,q4,bzero,q2]
         ·linarith only[m3,f8,erz,w0,w6,w3,w4,q0,ut,w7,m1,q3,w9,q4,bzero,q2]
         ·linarith only[j1,erz,w0,j5,w6,w3,w4,ezr,q0,w7,m1,q3,w9,q4,bzero,q2]
         ·linarith only[j1,erz,w0,w4,w6,w3,m3,q0,ut,w7,m1,q3,w9,q4,bzero,q2]
         ·linarith only[j1,w0,m3,erz,w6,w3,w4,q0,ut,w7,m1,q3,w9,q4,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         linarith only[j5,vr,ez,erz,w6,w8,ut,uv,q0,w7,m1,q3,f4,q4,bzero,q2]
       ·linarith only[j5,q6,ez,erz,w6,w8,h.q.he.2,un,q0,w7,m1,q3,ezr,q4,bzero,q2]
      ·linarith only[j5,w4,ez,w3,w6,erz,j8,q0,ut,w7,m1,q3,w9,q4,bzero,q2]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.alignedZero73 q8 j2 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,ezr,ut,w0,w6,q7,w9,q0,erz,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[j1,m3,ez,w0,w6,w3,erz,q0,ut,w7,m1,q3,q4,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[j1,f4,w9,q7,erz,w6,ezr,q0,un,w7,m1,q3,w0,q4,bzero,q2]
         ·linarith only[w4,f8,m3,erz,w6,ezr,q0,w3,w7,m1,q3,w0,q4,bzero,q2]
        ·linarith only[j5,q7,w0,hz.hw,w6,erz,w4,w9,q0,ut,w7,m1,q3,q4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,q7,w0,w9,w6,ezr,erz,q0,un,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[j1,hz.hw,w0,w4,w6,erz,m3,w9,q0,ut,w7,m1,q3,q4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,q7,q0,un,w6,w0,erz,ezr,w9,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[j1,hz.hw,w4,w6,erz,m3,w9,q0,ut,w7,m1,q3,w0,q4,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[j5,q1,ez,w4,w6,w8,vr,uv,q0,w7,m1,q3,f1,q4,bzero,q2]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.alignedZero73 q8 j2 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,ezr,ut,w0,w6,q7,w9,q0,erz,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[j1,m3,ez,w0,w6,w3,erz,q0,ut,w7,m1,q3,q4,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[j5,f4,w9,w0,w6,ezr,erz,q0,un,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[f8,m3,w0,w6,ezr,erz,q0,w3,w7,m1,q3,w4,q4,bzero,q2]
        ·linarith only[j5,q7,w0,w6,erz,w4,w9,q0,ut,w7,m1,q3,hz.hw,q4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,q7,w0,w9,w6,ezr,erz,q0,un,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[m3,j1,w0,w6,erz,w4,w9,q0,ut,w7,m1,q3,hz.hw,q4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[j5,q7,w0,w9,w6,ezr,erz,q0,un,w7,m1,q3,j1,q4,bzero,q2]
         ·linarith only[m3,j1,w0,w6,erz,w4,w9,q0,ut,w7,m1,q3,hz.hw,q4,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[j5,erz,ez,w4,w6,w8,vr,uv,q0,w7,m1,q3,f1,q4,bzero,q2]
    ·linarith only[j6,hz.hw,w0,az,ez,w6,bone,ezr,t9,erz,un,w7,m1,q3,q4,q2]
   ·rcases h.fix with q0|⟨q0,q9,j6⟩
    ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w3,h.so,m3,w4,w6,h.b0,j2,t9,q0,ut,w7,m1,q3,q1,j3,bzero,q2]
      ·linarith only[erz,w3,w4,w6,hz.hw,q0,ut,j5,w7,m1,q3,m3,j3,bzero,q2]
      ·linarith only[q1,w3,w6,ezr,erz,ez,q0,un,j5,w7,m1,q3,m3,j3,bzero,q2]
      ·linarith only[w4,ez,w3,w6,erz,j8,q0,ut,j5,w7,m1,q3,w9,j3,bzero,q2]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q7,q0]
        ·exfalso;linarith only[j2,q7]
        ·linarith only[q7,w0,w3,m3,w6,q0,erz,ut,w7,m1,q3,w4,j3,bzero,q2]
        ·linarith only[erz,w4,m3,w0,w6,ezr,f4,q0,w3,w7,m1,q3,j3,bzero,q2]
        ·linarith only[q7,w0,hz.hw,w6,erz,w4,w9,q0,ut,j5,w7,m1,q3,j3,bzero,q2]
        ·linarith only[q7,w0,hz.hw,w6,erz,w4,w9,q0,ut,m3,w7,m1,q3,j3,bzero,q2]
        ·linarith only[q7,q0,w0,w6,w4,w9,erz,hz.hw,m3,w7,m1,q3,ut,j3,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        exfalso;linarith only[vw,w0,q1,q6,vr,j8,w4,q2]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.zero66 with q7|q7|q7|q7
        ·exfalso;linarith only[q7,q0]
        ·exfalso;linarith only[j2,q7]
        ·rcases h.zero67 with j1|j1|j1|⟨j1,f8⟩|j1|j1|j1
         ·exfalso;linarith only[j1,q0]
         ·exfalso;linarith only[j2,j1]
         ·linarith only[j1,q0,m3,w6,w3,erz,ut,w0,w7,m1,q3,w4,j3,bzero,q2]
         ·linarith only[erz,m3,w0,w6,ezr,w4,q0,w3,f8,w7,m1,q3,j3,bzero,q2]
         ·linarith only[j1,w0,w6,erz,w4,w9,q0,ut,j5,w7,m1,q3,hz.hw,j3,bzero,q2]
         ·linarith only[j1,w0,w6,erz,w4,w9,q0,ut,m3,w7,m1,q3,hz.hw,j3,bzero,q2]
         ·linarith only[j1,w0,w6,erz,w4,w9,q0,ut,m3,w7,m1,q3,hz.hw,j3,bzero,q2]
        ·linarith only[ez,erz,q1,w6,q6,q7,j8,q0,ut,j5,w7,m1,q3,j3,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        exfalso;linarith only[w0,q1,q6,vr,vw,j8,w4,q2]
     ·exfalso;linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[m3,ez,ezr,w4,w6,j2,q0,q1,w7,m1,q3,w8,j3,bzero,q2]
      ·linarith only[erz,w3,w4,w6,hz.hw,q0,ut,j5,w7,m1,q3,m3,j3,bzero,q2]
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[q6,j2]
       ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
        ·linarith only[w9,w4,erz,w6,q7,q6,q0,ut,j5,w7,m1,q3,m3,j3,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         linarith only[vr,ez,erz,w6,w8,ut,uv,q0,j5,w7,m1,q3,f4,j3,bzero,q2]
       ·linarith only[q6,ez,erz,w6,w8,h.q.he.2,un,q0,j5,w7,m1,q3,ezr,j3,bzero,q2]
      ·linarith only[w4,ez,w3,w6,erz,j8,q0,ut,j5,w7,m1,q3,w9,j3,bzero,q2]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q7,q0]
        ·exfalso;linarith only[j2,q7]
        ·linarith only[ez,m3,w0,w6,q7,erz,q0,ut,w7,m1,q3,w3,j3,bzero,q2]
        ·linarith only[f4,m3,erz,w6,ezr,q0,w3,w4,w7,m1,q3,w0,j3,bzero,q2]
        ·linarith only[q7,w0,hz.hw,w6,erz,w4,w9,q0,ut,j5,w7,m1,q3,j3,bzero,q2]
        ·linarith only[q7,w0,hz.hw,w6,erz,w4,w9,q0,ut,m3,w7,m1,q3,j3,bzero,q2]
        ·linarith only[q7,q0,w0,w6,w4,w9,erz,hz.hw,m3,w7,m1,q3,ut,j3,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[q1,ez,w4,w6,w8,vr,uv,q0,j5,w7,m1,q3,f1,j3,bzero,q2]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q7,q0]
        ·exfalso;linarith only[q7,j2]
        ·linarith only[ez,m3,erz,w6,q7,w0,q0,ut,w7,m1,q3,w3,j3,bzero,q2]
        ·linarith only[f4,m3,w0,w6,ezr,erz,q0,w3,w4,w7,m1,q3,j3,bzero,q2]
        ·linarith only[q7,w0,w6,erz,w4,w9,q0,ut,j5,w7,m1,q3,hz.hw,j3,bzero,q2]
        ·linarith only[q7,w0,w6,erz,w4,w9,q0,ut,m3,w7,m1,q3,hz.hw,j3,bzero,q2]
        ·linarith only[q7,w0,w6,erz,w4,w9,q0,ut,m3,w7,m1,q3,hz.hw,j3,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[erz,ez,w4,w6,w8,vr,uv,q0,j5,w7,m1,q3,f1,j3,bzero,q2]
    ·linarith only[hz.hw,w0,az,ez,w6,bone,ezr,t9,erz,un,j6,w7,m1,q3,j3,q2]
  ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q5,q4⟩
   ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
    ·linarith only[w3,ez,az,hz.hw,w6,q0,w4,t9,um,bone,w7,m1,q3,q4,bzero,q2]
    ·linarith only[q9,hz.hw,ez,az,w9,w6,erz,w4,bone,ezr,w7,m1,q3,q4,h.pay.floor,q2]
    ·rcases h.fix with q1|⟨q1,j4,f0⟩
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩|⟨q8,j2,j8,j5⟩
      ·exfalso;linarith only[q8,q1]
      ·linarith only[q0,m3,ez,ezr,w4,w6,j2,q1,w7,m1,q3,w8,q4,bzero,q2]
      ·linarith only[j5,erz,w3,w4,w6,hz.hw,m3,q1,ut,w7,m1,q3,q4,bzero,q2]
      ·linarith only[j5,ezr,ez,erz,w6,w8,h.q.he.2,un,q1,w7,m1,q3,m3,q4,bzero,q2]
      ·linarith only[j5,w4,w3,erz,w6,j8,ez,q1,ut,w7,m1,q3,w9,q4,bzero,q2]
      ·linarith only[j5,q0,ez,erz,w6,ezr,w4,q1,w7,m1,q3,m3,q4,bzero,q2]
      ·linarith only[j5,erz,ez,w8,w6,ezr,w4,q1,w7,m1,q3,m3,q4,bzero,q2]
     ·linarith only[f0,hz.hw,ez,az,w9,w6,erz,w4,bone,w7,m1,q3,ezr,q4,q0,q2]
  ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q5,q4⟩
   ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
    ·exfalso;linarith only[az,w0,q0,hz.hw,h.b0,w3,w4,h.so,q2]
    ·linarith only[q9,hz.hw,ez,az,w9,w6,erz,w4,bone,ezr,w7,m1,q3,q4,h.pay.floor,q2]
    ·linarith only[q0,ez,az,hz.hw,w6,erz,w4,bone,w7,m1,q3,ezr,q4,bzero,q2]
  ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·linarith only[kz,kwz,ez,w6,w8,uk,t9,bone,w7,q4,q3,uv,j3,bzero,q2]
   ·linarith only[kz,kwz,ez,w6,w8,uk,t9,bone,w7,m1,q3,uv,j3,bzero,q2]
   ·linarith only[uk,ez,kwz,w6,w8,t9,uv,bone,w7,m1,q3,kz,q4,bzero,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.floor;have t9:=h.pay.pos;have w1:=h.q.he.2;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m1:=h.q.hX;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f7⟩|⟨q2,q3,f7⟩|⟨q2,q3⟩
  ·rcases hf with q5|q5
   ·linarith only[w8,q5,w1,h.q.hK,t8,w6,av,w4,t9,bone,w7,m1,q3,uv,jetCost,bzero,hg]
   ·linarith only[q2,q5,w1,m7,w8,w6,m6,w4,av,t9,bone,un,w7,m1,q3,jetCost,bzero,hg]
  ·rcases h.far1 hg more q2 with q5|q5
   ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
    ·rcases hf with q1|q1
     ·linarith only[m7,q2,w4,q0,w6,m6,w1,q1,t9,bone,w7,q5,q3,um,jetCost,bzero,hg]
     ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
      ·linarith only[m7,q2,w1,h.q.ha,w8,w6,m6,av,q1,t9,q8,q0,w7,q5,q3,jetCost,bzero,hg]
      ·linarith only[m7,q2,w1,q8,h.q.ha,un,w6,m6,q0,q1,t9,w8,bone,w7,q5,q3,jetCost,hg]
    ·rcases hf with q1|q1
     ·linarith only[m7,q2,w4,w8,w6,m6,w1,q1,t9,uv,f6,w7,q5,q3,jetCost,bzero,hg]
     ·linarith only[m7,q2,w1,w8,ut,w6,m6,q9,q1,t9,uv,f6,w7,q5,q3,jetCost,bzero,hg]
   ·linarith only[m7,q2,w4,w8,gr,w1,m6,cm,t9,uv,bone,w7,m1,q3,jetCost,bzero,q5]
  ·rcases id hp with q5|⟨q5,q4⟩|q5
   ·exfalso;linarith only[q5,q2]
   ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
    ·rcases hf with q1|q1
     ·linarith only[t9,m7,q1,w1,q0,w6,m6,hg,w4,bone,q4,m1,f7,um,jetCost,bzero,q2]
     ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
      ·linarith only[t9,her,q1,ef,w6,w8,m7,m6,q0,hg,q8,av,q4,m1,f7,jetCost,bzero,q2]
      ·linarith only[q8,her,q1,q2,h.q.ha,w8,m7,m6,q0,hg,bone,t9,un,q4,m1,f7,jetCost,w6]
    ·rcases hf with q1|q1
     ·linarith only[t9,m7,q1,w1,w6,m6,w8,hg,w4,uv,f6,q4,m1,f7,jetCost,bzero,q2]
     ·rcases step53 r (33) with q8|q8
      ·exfalso;linarith only[j9,q1,q9,q5,hg,q8]
      ·linarith only[w1,cm,ie,w8,q9,q8,m7,m6,t9,q1,uv,f6,q4,m1,f7,jetCost,bzero,q2]
   ·linarith only[hw,t8,ie,w1,her,gr,av,cm,w8,uv,bone,w7,m1,f7,jetCost,bzero,q5]
  ·linarith only[hw,t8,ie,av,w1,her,gr,bone,cm,uv,w8,w7,m1,f7,jetCost,bzero,q2]
  ·linarith only[hw,t8,ie,av,w1,her,gr,uv,cm,w8,bone,w7,m1,q3,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w1:=h.q.he.2;have w4:=h.q.hv.2;have w6:=h.q.hc;have w8:=h.q.hi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q5,q4⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w4,m7,w8,q0,w6,m6,w1,av,t9,bone,un,q5,hX,wax1,hg,lmu,bzero,q4]
    ·linarith only[m7,hk,w4,w8,q0,w6,m6,w1,t9,uv,bone,q5,hX,wax1,hg,lmu,bzero,q4]
   ·obtain ⟨q5,q4,j3,f3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w4,m7,w8,q0,w6,m6,w1,av,t9,bone,un,wax3,q5,f3,hg,xmu,bzero,wax1]
    ·linarith only[m7,hk,w4,w8,q0,w6,m6,w1,t9,uv,bone,wax3,q5,f3,hg,xmu,bzero,wax1]
   ·obtain ⟨q5,q4,j3,f3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w4,m7,w8,q5,w6,m6,w1,av,t9,bone,un,f3,q0,xmu,hg,lmu,bzero,wax3]
    ·linarith only[m7,hk,w4,w8,q5,w6,m6,w1,t9,uv,bone,f3,q0,xmu,hg,lmu,bzero,wax3]
   ·obtain ⟨q5,q4,j3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,m7,w8,q0,j0,m6,w1,av,t9,bone,ue,rv,j3,xmu,uv,cm,lmu,bzero,wax2]
    ·have q1:=q0
     rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
      ·linarith only[m7,hk,ue,q8,j0,m6,h.q.hs,re,t9,q6,wax1,j3,wax0,ur,cm,bzero,wax2]
      ·linarith only[h.q.hK,hk,re,q6,q8,j0,w8,t9,bone,un,wax1,j3,wax0,h.q.hr,cm,wax2]
     ·have vr:=hv q8
      linarith only[m7,hk,ut,j0,m6,w8,w1,t9,q8,g5,wax1,j3,wax0,rv,cm,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q5|q5
   ·rcases nu with q0|q0
    ·linarith only[hk,w4,m7,w8,q5,av,m6,w1,cm,t9,bone,un,y,hX,xmu3,lmu3,y3,q0,bzero,j0]
    ·linarith only[cm,hk,ue,q0,q5,m7,m6,uv,w1,xmu3,bone,y,w8,rv,t9,av,y3,lmu3,bzero,j0]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,w4,q5,q0,m7,m6,un,w1,lmu3,bone,xmu3,w8,lmu,y,av,y3,t9,bzero,j0]
    ·linarith only[m7,hk,w8,q5,w1,m6,cm,t9,uv,bone,y,rv,xmu3,lmu3,ue,y3,q0,bzero,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m1:=h.q.hX;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5⟩
  ·have extraJ:=mainJ j0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY j0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,m6,w4,w3,m7,m0,wax0,hg]
   ·exfalso;linarith only[w3,hw,w4,m0,m7,m6,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨q5,q4,j3⟩
    ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·rcases h.uCases with q8|⟨q8,j2,j8,j5,g5⟩
       ·rcases step53 r (31) with q6|q6
        ·exfalso;linarith only[m7,high.eq,w3,m0,m6,hg,q6,w4,wax0]
        ·linarith only[m6,m7,q1,cm,q6,j0,w1,w4,t9,q8,hw,wax1,m1,wax2,j3,bzero,wax0]
       ·exfalso;linarith only[high.eq,m6,j8,m7,hg,w4,w3,hw,wax0]
      ·linarith only[q1,high.eq,t9,av,q0,m7,w6,m6,un,hg,bone,la,w1,wax1,m1,wax2,j3,wax0]
     ·exfalso;linarith only[j9,high.eq,q9,hg,hw,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q5,q4⟩
    ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·rcases h.uCases with q8|⟨q8,j2,j8,j5,g5⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with q6|q6
        ·exfalso;linarith only[q6,high.eq,w4,w3,m0,m7,m6,w1,hg,wax0]
        ·rcases step53 r (28) with q7|q7
         ·exfalso;linarith only[w3,high.eq,q6,m0,ie,m7,q7,hg,m6,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (14) with j1|j1
          ·rcases step53 k (17) with f2|f2
           ·linarith only[cm,q0,m7,q8,f2,q7,j0,m6,t9,q6,q1,w7,m1,wax1,wax0,bzero,q4]
           ·linarith only[hg,f2,j1,t9,la,w6,m6,q0,q8,wax0,high.eq,q1,w7,m1,wax1,q7,bzero,q4]
          ·linarith only[cm,w0,q1,t9,w8,j0,m6,q0,wax0,q8,w7,m1,wax1,m7,j1,bzero,q4]
       ·rcases step53 r (30) with q6|q6
        ·linarith only[w4,high.eq,w1,m7,j8,t9,w6,q6,wax0,hg,m6,um,q1,w7,m1,wax1,bzero,q4]
        ·linarith only[cm,q6,w8,q1,t9,j0,m6,uv,m7,wax0,j2,w7,m1,wax1,w1,bzero,q4]
      ·linarith only[q1,high.eq,q0,la,m0,w4,w6,m6,un,hg,t9,bone,w7,m1,wax1,wax0,m7,q4]
     ·rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
      ·exfalso;linarith only[high.eq,q9,j9,q1,hg,w1,wax0]
      ·linarith only[ut,ie,high.eq,w8,q1,j0,wax0,t9,uv,f6,w7,m1,wax1,q9,cm,bzero,q4]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨q5,q4,j3,f3⟩
    ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·linarith only[q0,high.eq,m6,la,m7,w8,w6,w1,t9,f3,av,q1,wax1,wax2,wax3,hg,bzero,wax0]
      ·linarith only[bone,high.eq,m6,la,m0,q1,w6,m7,t9,f3,un,w4,wax1,wax2,wax3,hg,q0,wax0]
     ·linarith only[m6,high.eq,ut,m7,q9,t9,w6,w1,w8,f3,uv,f6,wax1,wax2,wax3,hg,bzero,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨q5,q4,j3⟩
    ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·rcases h.uCases with q8|⟨q8,j2,j8,j5,g5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q6|q6
        ·exfalso;linarith only[w4,w3,q6,m0,high.eq,w1,m6,hg,m7,wax0]
        ·rcases step53 k (20) with q7|q7
         ·linarith only[ie,w3,q7,m6,j0,m7,t9,cm,q6,q8,q1,w7,wax1,wax2,j3,bzero,wax0]
         ·rcases step53 r (22) with j1|j1
          ·exfalso;linarith only[hg,high.eq,q7,m0,j1,wax0]
          ·linarith only[w8,q6,q8,j1,j0,m6,q0,cm,t9,m7,q1,w7,wax1,wax2,j3,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
        ·exfalso;linarith only[q6,m7,w3,j8,high.eq,m6,w1,hg,w4,wax0]
        ·rcases step53 k (21) with q7|q7
         ·linarith only[w3,t9,m7,j0,m6,q7,ie,q6,um,q1,w7,wax1,wax2,cm,j3,bzero,wax0]
         ·linarith only[q7,q6,high.eq,j8,w6,q0,cm,w8,um,q1,w7,wax1,wax2,t9,j3,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q8|q8
       ·exfalso;linarith only[q8,m0,high.eq,w1,m6,hg,m7,w4,w3,wax0]
       ·rcases step53 k (20) with q6|q6
        ·linarith only[ie,bone,q6,m6,j0,q1,t9,cm,q8,un,m7,w7,wax1,wax2,j3,w3,wax0]
        ·linarith only[q1,high.eq,w8,q0,m0,q6,w6,m6,t9,bone,un,hg,w7,wax1,wax2,j3,la,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
      ·exfalso;linarith only[q1,q9,high.eq,j9,w1,hg,wax0]
      ·linarith only[q1,t8,high.eq,ie,q0,w8,j0,cm,uv,f6,w7,wax1,wax2,q9,j3,bzero,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨q5,q4,j3,f3⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩|⟨q5,q4,j3,f3⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3,_⟩|⟨q5,q4⟩
     ·exfalso;linarith only[q5,wax0]
     ·exfalso;linarith only[q5,wax0]
     ·exfalso;linarith only[q5,wax0]
     ·exfalso;linarith only[q5,wax0]
     ·exfalso;linarith only[q5,wax0]
     ·exfalso;linarith only[q5,wax0]
     ·exfalso;linarith only[q5,wax0]
     ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩|⟨q0,q9,j6,j9,f6⟩
      ·linarith only[q9,high.w2,w4,t8,ie,j0,lm,cm,bone,av,w7,m1,y7,uv,q4,high.eq,wax0]
      ·rcases step53 p (213) with q1|q1
       ·linarith only[j9,w3,high.eq,w1,q9,j0,cm,ie,q0,ut,w7,m1,y7,q1,q4,bzero,wax0]
       ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
        ·rcases step53 e (0) with q6|q6
         ·linarith only[w8,q9,q6,m0,high.eq,j0,cm,ie,j9,q0,ut,w7,m1,y7,q4,bzero,wax0]
         ·rcases step53 k (34) with q7|q7
          ·linarith only[q1,q7,lm,high.w2,high.eq,q6,j0,av,cm,q0,w4,w7,m1,y7,q4,bzero,wax0]
          ·linarith only[q8,j6,q7,m0,high.eq,j0,cm,q6,j9,q0,ut,w7,m1,y7,q4,bzero,wax0]
        ·linarith only[w1,q8,cm,high.eq,high.w2,w4,j0,j9,uv,q0,w7,m1,y7,j2,q4,bzero,wax0]
      ·rcases h.vCases with q1|⟨q1,j4,f0,j7,g7,o7⟩
       ·linarith only[j9,cm,lm,j0,w1,q9,q1,q0,ut,w7,m1,y7,high.eq,q4,bzero,wax0]
       ·exfalso;linarith only[w8,j6,high.w2,w1,q1,j4]
      ·linarith only[j9,w3,cm,high.eq,ie,q9,j0,w0,lm,q0,ut,w7,m1,y7,q4,bzero,wax0]
      ·linarith only[j9,cm,w0,q9,high.eq,j0,w3,lm,q0,ut,w7,m1,y7,ie,q4,bzero,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q5,q4⟩
     ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩|⟨q0,q9,j6,j9,f6⟩
      ·linarith only[q9,av,w4,high.w2,ie,j0,cm,high.eq,lm,bone,w7,m1,wax1,uv,q4,t8,ge8]
      ·linarith only[j9,high.eq,w3,q9,w1,j6,j0,cm,high.w2,q0,ut,w7,m1,wax1,q4,bzero,ge8]
      ·linarith only[j9,w1,cm,high.w5,w4,j0,high.w2,w8,uv,q0,w7,m1,wax1,high.eq,q4,bzero,ge8]
      ·linarith only[j9,lm,w0,high.eq,ie,q9,j0,w3,cm,q0,ut,w7,m1,wax1,q4,bzero,ge8]
      ·linarith only[j9,w3,cm,q9,w0,j0,high.eq,lm,q0,ut,w7,m1,wax1,ie,q4,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases h.vCases with q5|⟨q5,q4,j3,f3,g4,o9⟩
   ·rcases hb2 j0 with q0|⟨q0,q9⟩|q0
    ·linarith only[av,high.eq,la,f5,q5,q0,m6,w1,m7,t9,bone,un,w7,m1,y,y3,bzero,j0]
    ·linarith only[la,w4,q5,f5,high.eq,m0,m6,t9,j0,m7,av,bone,q9,m1,y,y3,bzero,q0]
    ·linarith only[t9,q0,w8,lm,f5,high.eq,q5,un,j0,w0,av,bone,w7,m1,y,y3,bzero]
   ·linarith only[la,high.eq,w1,f5,high.w2,w8,m6,q5,av,t9,g4,w7,m1,y,ut,y3,bzero,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 j0 with q5|⟨q5,q4,j3⟩|q5
   ·linarith only[av,f5,w4,q5,w8,high.eq,m6,w1,m7,t9,bone,un,w7,m1,y,y3,bzero,j0]
   ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·rcases h.uCases with q8|⟨q8,j2,j8,j5,g5⟩
      ·linarith only[t9,f5,lm,q0,q8,high.eq,la,m6,w0,j0,av,q1,q4,j3,y,y3,bzero,q5]
      ·linarith only[f5,w8,j8,high.eq,m7,t9,q0,j0,m6,um,q1,q4,j3,y,w1,y3,bzero,q5]
     ·linarith only[q1,f5,lm,q0,m0,high.eq,la,m6,bone,j0,un,t9,q4,j3,y,y3,w0,q5]
    ·linarith only[ut,j0,w8,t9,high.eq,high.w2,w1,cm,q0,f6,q4,j3,y,q9,y3,bzero,q5]
   ·linarith only[q5,j0,uv,lm,ie,high.eq,t8,cm,high.w2,av,bone,w7,m1,y,w1,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   linarith only[av,high.eq,la,high.w2,f5,lm,m6,w8,m7,t9,bone,w1,w7,m1,y,y3,bzero,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G128Boost73psiex301a0n0M1:JRulesB72 .e .psi 128 ⟨1290173027207943075722403840,1137892997610632250613064448,-1351794467453592209361897472,262599141181832026422463880,834449426992476306986611320,-1097048568174308333409075200,-185271217131086591843687032,0,41687208808440216347763773,1351794467453592209361897472,25972057219664760528957440,-127372949639641937976411136,-471870684096301566088839410,0,46908645941482680803581976,0,6281836846983189837055634⟩ 27472293741822078449754856 15716451564147415910620416:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w0:=h.q.he.1;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have w9:=h.q.hr;have m3:=h.limit;have m5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f7,g2⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3,g4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[q2,ue,w3,erz,w8,w6,m5,ezr,t9,q1,q3,g2,f3,j9,bzero]
     ·linarith only[q2,re,erz,ezr,w6,m5,w8,t9,bone,un,q3,g2,f3,j9,q1]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[q2,ue,w3,erz,w8,w6,m5,ezr,t9,q1,q3,g2,f3,f6,bzero]
     ·linarith only[q2,re,erz,ezr,w6,m5,w8,t9,bone,un,q1,q3,g2,f3,f6]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[q2,ue,w3,erz,w8,w6,m5,ezr,t9,q1,q3,g2,g4,j9,bzero]
     ·linarith only[q2,re,erz,ezr,w6,m5,w8,t9,bone,un,q1,q3,g2,g4,j9]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[q2,ue,w3,erz,w8,w6,m5,ezr,t9,q1,q3,g2,g4,f6,bzero]
     ·linarith only[q2,re,erz,ezr,w6,m5,w8,t9,bone,un,q1,q3,g2,g4,f6]
  ·rcases h.noGPay with q5|⟨q5,q4⟩|q5
   ·exfalso;linarith only[hz.hw,w0,az,q5,h.b0,w3,w4,h.so,q2]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·exfalso;linarith only[q5,q0]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩|⟨q1,j4,f0⟩
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩|⟨q8,j2,j8⟩
      ·linarith only[q4,hz.hw,w9,az,q5,w6,bone,erz,q9,w3,av,w7,q3,j4,j2,m5,q2]
      ·linarith only[hz.hw,w9,az,q5,w6,bone,erz,q9,w3,av,q4,w7,q3,j4,j8,m5,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩|⟨q8,j2,j8⟩
      ·linarith only[hz.hw,w9,az,q5,w6,bone,erz,q9,w3,av,q4,w7,q3,f0,j2,m5,q2]
      ·linarith only[hz.hw,w9,az,q5,w6,bone,erz,q9,w3,av,q4,w7,q3,f0,j8,m5,q2]
   ·have mixZ:=pickZero73_1 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q9⟩|⟨q0,q9,j6⟩
    ·rcases h.zeros60 with ⟨q1,j4⟩|⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩
     ·rcases h.cash67 with q8|⟨q8,j2⟩
      ·exfalso;linarith only[q1,q8]
      ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q6,f1⟩|⟨q6,f1,f9⟩
       ·linarith only[j4,hz.hw,q1,az,av,w6,m5,j2,erz,w3,w9,w7,q3,q9,bone,f1,q2]
       ·linarith only[hz.hw,q1,az,av,w6,m5,j2,erz,w3,w9,j4,w7,q3,q9,bone,f9,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩|⟨q8,j2,j8⟩
      ·linarith only[q5,m3,ez,ezr,q1,w6,m5,j4,un,re,w7,q3,q9,w8,j2,bzero,q2]
      ·linarith only[m3,ez,ezr,q1,w6,m5,j4,un,re,q5,w7,q3,q9,w8,j8,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩|⟨q8,j2,j8⟩
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f1⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q1]
       ·exfalso;linarith only[q6,j4]
       ·linarith only[j7,ezr,w3,erz,w6,m5,hz.hw,f0,q1,un,w7,q3,q9,q6,j2,bzero,q2]
       ·linarith only[q6,erz,w4,w6,m5,hz.hw,w9,w0,q1,ut,w7,q3,q9,m3,j2,bzero,q2]
       ·linarith only[q6,un,erz,w6,m5,ezr,m3,f1,q1,w9,w7,q3,q9,w3,j2,bzero,q2]
       ·linarith only[q6,w4,w3,ezr,q1,w6,m5,erz,w0,f0,ut,w7,q3,q9,j2,bzero,q2]
       ·linarith only[q6,w9,q1,w6,m5,w0,erz,w3,ezr,w4,w7,q3,q9,m3,j2,bzero,q2]
       ·linarith only[q6,q1,m3,erz,w4,w6,m5,w0,w3,w9,w7,q3,q9,ezr,j2,bzero,q2]
      ·linarith only[erz,w3,w4,w6,m5,hz.hw,m3,q1,ut,j7,w7,q3,q9,w9,j8,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩|⟨q8,j2,j8⟩
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q1]
       ·exfalso;linarith only[j4,q6]
       ·rcases h.alignedZero73 q1 j4 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[j7,w9,w0,erz,w6,m5,ezr,q7,q1,w3,w7,q3,q9,j1,j2,bzero,q2]
         ·linarith only[j1,erz,ez,w9,w0,w6,m5,w3,q1,ut,w7,q3,q9,m3,j2,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[j7,f4,w0,w9,w6,m5,ezr,erz,q1,w3,w7,q3,q9,j1,j2,bzero,q2]
         ·linarith only[m3,f8,ut,w9,w6,m5,w0,erz,w3,q1,w7,q3,q9,ez,j2,bzero,q2]
        ·linarith only[j7,q7,re,w6,m5,q1,w4,erz,w3,ut,w7,q3,q9,w9,j2,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,w0,erz,w6,m5,ezr,j7,q1,w3,w7,q3,q9,j1,j2,bzero,q2]
         ·linarith only[j1,erz,w4,w6,m5,w3,m3,w0,q1,ut,w7,q3,q9,w9,j2,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,j7,w0,w6,m5,ezr,erz,q1,w3,w7,q3,q9,j1,j2,bzero,q2]
         ·linarith only[j1,w0,m3,erz,w6,m5,ut,w4,w3,q1,w7,q3,q9,w9,j2,bzero,q2]
       ·linarith only[j7,q6,ez,erz,w6,m5,w8,q1,un,re,w7,q3,q9,ezr,j2,bzero,q2]
      ·linarith only[ezr,ez,erz,w6,m5,w8,q1,un,re,j7,w7,q3,q9,m3,j8,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩|⟨q8,j2,j8⟩
      ·linarith only[j7,q1,ez,w9,erz,w6,m5,f0,w3,w0,ut,w7,q3,q9,j2,bzero,q2]
      ·linarith only[q1,ez,w9,erz,w6,m5,f0,w3,w0,ut,j7,w7,q3,q9,j8,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩|⟨q8,j2,j8⟩
      ·rcases h.alignedZero73 q1 j4 with ⟨q6,alignedPay⟩|⟨⟨q6,f1⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[j7,q1,ezr,w0,w6,m5,hz.hw,q6,w9,erz,w7,q3,q9,q7,j2,bzero,q2]
        ·linarith only[m3,q7,ez,erz,w3,w6,m5,w9,q1,ut,w7,q3,q9,w0,j2,bzero,q2]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[f1,erz,q6,w0,w6,m5,w9,ezr,q1,w3,w7,q3,q9,q7,j2,bzero,q2]
        ·linarith only[f4,erz,w9,w0,w6,m5,m3,ezr,q1,w3,w7,q3,q9,w4,j2,bzero,q2]
       ·linarith only[j7,q6,w3,hz.hw,w6,m5,erz,w9,q1,ut,w7,q3,q9,w4,j2,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q6,w9,w0,erz,w6,m5,ezr,j7,q1,w3,w7,q3,q9,q7,j2,bzero,q2]
        ·linarith only[q7,w4,hz.hw,w9,w6,m5,erz,m3,q1,ut,w7,q3,q9,w3,j2,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q6,w9,w0,erz,w6,m5,ezr,j7,q1,w3,w7,q3,q9,q7,j2,bzero,q2]
        ·linarith only[q7,w4,hz.hw,erz,w6,m5,m3,w9,q1,ut,w7,q3,q9,w3,j2,bzero,q2]
      ·linarith only[q5,ez,w8,w6,m5,ezr,q1,un,re,j7,w7,q3,q9,m3,j8,bzero,q2]
     ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩|⟨q8,j2,j8⟩
      ·rcases h.alignedZero73 q1 j4 with ⟨q6,alignedPay⟩|⟨⟨q6,f1⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[j7,w9,q1,w0,w6,m5,hz.hw,q6,ut,erz,w7,q3,q9,q7,j2,bzero,q2]
        ·linarith only[m3,q7,ez,erz,w3,w6,m5,w9,q1,ut,w7,q3,q9,w0,j2,bzero,q2]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[j7,f1,w9,w0,w6,m5,ezr,erz,q1,w3,w7,q3,q9,q7,j2,bzero,q2]
        ·linarith only[f4,w0,w9,m3,w6,m5,ezr,erz,q1,w3,w7,q3,q9,w4,j2,bzero,q2]
       ·linarith only[j7,q6,w3,hz.hw,w6,m5,erz,w9,q1,ut,w7,q3,q9,w4,j2,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q6,erz,w0,w9,w6,m5,ezr,j7,q1,w3,w7,q3,q9,q7,j2,bzero,q2]
        ·linarith only[q7,w9,w3,hz.hw,w6,m5,erz,m3,q1,ut,w7,q3,q9,w4,j2,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q6,erz,w0,w9,w6,m5,ezr,j7,q1,w3,w7,q3,q9,q7,j2,bzero,q2]
        ·linarith only[q7,w9,w4,hz.hw,w6,m5,erz,m3,q1,ut,w7,q3,q9,w3,j2,bzero,q2]
      ·linarith only[q5,ez,w8,w6,m5,ezr,q1,un,re,j7,w7,q3,q9,m3,j8,bzero,q2]
    ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q1,j4⟩|⟨q1,j4,f0⟩
     ·linarith only[w9,ez,az,hz.hw,w6,m5,erz,w3,bone,q5,w7,q3,j6,ezr,j4,bzero,q2]
     ·linarith only[w9,ez,az,hz.hw,w6,m5,erz,w3,bone,q5,w7,q3,j6,ezr,f0,bzero,q2]
  ·rcases h.noGPay with q5|⟨q5,q4⟩|q5
   ·exfalso;linarith only[h.so,hz.hw,w0,az,q5,h.b0,w3,w4,q2]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·exfalso;linarith only[q5,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[q4,hz.hw,w9,az,q5,w6,bone,erz,q9,w3,av,w7,q3,j4,j2,m5,q2]
   ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩
    ·rcases h.cash67 with q1|⟨q1,j4⟩
     ·exfalso;linarith only[q0,q1]
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q8,j2⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q6,f1⟩
       ·linarith only[q9,hz.hw,bone,az,av,w6,m5,j4,erz,q0,w9,w7,q3,j2,w3,f1,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[q5,m3,ez,ezr,q0,w6,m5,q9,un,re,w7,q3,j4,w8,j2,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,erz,w3,w4,w6,m5,hz.hw,m3,q0,ut,w7,q3,j4,w9,j2,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,ezr,ez,erz,w6,m5,w8,q0,un,re,w7,q3,j4,m3,j2,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,q0,ez,w9,erz,w6,m5,j6,w3,w0,ut,w7,q3,j4,j2,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,q5,ez,w8,w6,m5,ezr,q0,un,re,w7,q3,j4,m3,j2,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,q5,ez,w8,w6,m5,ezr,q0,un,re,w7,q3,j4,m3,j2,bzero,q2]
  ·rcases h.noGPay with q5|⟨q5,q4⟩|q5
   ·exfalso;linarith only[h.so,hz.hw,w0,az,q5,h.b0,w3,w4,q2]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·exfalso;linarith only[q5,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[q4,hz.hw,w9,az,q5,w6,m5,bone,q9,w3,av,w7,q3,j4,j2,erz,q2]
   ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩
    ·rcases h.cash67 with q1|⟨q1,j4⟩
     ·exfalso;linarith only[q0,q1]
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q8,j2⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q6,f1⟩
       ·linarith only[q9,hz.hw,q0,az,w3,w6,m5,j4,erz,w9,av,w7,q3,j2,bone,f1,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[q5,m3,ez,ezr,q0,w6,m5,q9,un,re,w7,q3,j4,w8,j2,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,erz,w3,w4,w6,m5,hz.hw,m3,q0,ut,w7,q3,j4,w9,j2,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,ezr,ez,erz,w6,m5,w8,q0,un,re,w7,q3,j4,m3,j2,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,q0,ez,w9,erz,w6,m5,j6,w3,w0,ut,w7,q3,j4,j2,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,q5,ez,w8,w6,m5,ezr,q0,un,re,w7,q3,j4,m3,j2,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q8,j2⟩
      ·linarith only[j9,q5,ez,w8,w6,m5,ezr,q0,un,re,w7,q3,j4,m3,j2,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·linarith only[ez,kwz,w6,m5,w8,uk,t9,uv,bone,w7,q3,j3,kz,j6,bzero,q2]
    ·linarith only[ez,kwz,w6,m5,w8,uk,t9,uv,bone,w7,q3,j3,kz,j6,bzero,q2]
    ·exfalso;linarith only[q5,q0]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·linarith only[ez,kwz,w6,m5,w8,uk,t9,uv,bone,w7,q3,j3,kz,j6,bzero,q2]
    ·linarith only[ez,kwz,w6,m5,w8,uk,t9,uv,bone,w7,q3,j3,kz,j6,bzero,q2]
    ·exfalso;linarith only[q5,q0]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·exfalso;linarith only[q0,q5]
    ·linarith only[ez,kwz,w6,m5,w8,uk,t9,uv,bone,w7,q3,q4,kz,q9,bzero,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m5:=h.bi;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f7⟩|⟨q2,q3,f7⟩|⟨q2,q3⟩
  ·rcases hf with q5|q5
   ·rcases costs53 mix hp with ⟨q0,q9⟩|⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·linarith only[w8,q5,ie,w1,w6,m5,uk,t9,bone,w7,q3,q9,uv,jetCost,bzero,hg]
    ·linarith only[m7,q0,ie,w8,w6,m5,q5,t9,uv,bone,w7,q3,j6,w0,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q9⟩|⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·linarith only[q2,q5,w0,m7,h.q.ha,w6,h.b0,w8,av,t9,bone,w3,w7,q3,q9,jetCost,bzero,hg]
    ·linarith only[m7,q2,w3,w0,w8,w6,h.b0,av,q5,t9,bone,un,w7,q3,j6,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
  ·rcases hf with q5|q5
   ·rcases costs53 mix hp with ⟨q0,q9⟩|⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·exfalso;linarith only[q2,q0]
    ·linarith only[m7,q2,w8,w6,m5,ie,q5,t9,uv,bone,w7,q3,j6,w0,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q9⟩|⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·exfalso;linarith only[q2,q0]
    ·linarith only[m7,q2,w3,w0,w8,w6,h.b0,av,q5,t9,bone,un,w7,q3,j6,jetCost,bzero,hg]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
  ·rcases hf with q5|q5
   ·rcases id hp with q0|⟨q0,q9⟩|q0
    ·exfalso;linarith only[q0,q2]
    ·rcases costs53 mix hp with ⟨q1,j4⟩|⟨q1,j4,f0⟩|⟨q1,j4,f0⟩|⟨q1,j4⟩
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[j4,q2]
     ·linarith only[t9,m7,q5,ie,w8,w6,m5,hg,uv,bone,q9,f7,f0,w0,jetCost,bzero,q2]
     ·exfalso;linarith only[q0,q1]
    ·rcases costs53 mix hp with ⟨q1,j4⟩|⟨q1,j4,f0⟩|⟨q1,j4,f0⟩|⟨q1,j4⟩
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[j4,q0]
     ·exfalso;linarith only[q1,q0]
     ·linarith only[t9,m7,q5,ie,w8,w6,m5,hg,uv,bone,w7,f7,j4,w0,jetCost,bzero,q0]
   ·rcases id hp with q0|⟨q0,q9⟩|q0
    ·exfalso;linarith only[q0,q2]
    ·rcases costs53 mix hp with ⟨q1,j4⟩|⟨q1,j4,f0⟩|⟨q1,j4,f0⟩|⟨q1,j4⟩
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[j4,q2]
     ·linarith only[t9,m7,q5,av,w3,w8,w6,h.b0,w0,hg,bone,un,q9,f7,f0,jetCost,bzero,q0]
     ·exfalso;linarith only[q0,q1]
    ·rcases costs53 mix hp with ⟨q1,j4⟩|⟨q1,j4,f0⟩|⟨q1,j4,f0⟩|⟨q1,j4⟩
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[j4,q0]
     ·exfalso;linarith only[q1,q0]
     ·linarith only[t8,q5,av,ie,w8,hw,m5,her,cm,w1,un,bone,w7,f7,j4,jetCost,bzero,q0]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q5,q2]
   ·exfalso;linarith only[q4,q2]
   ·exfalso;linarith only[q5,q2]
   ·linarith only[hw,t8,ie,av,w1,her,gr,m5,bone,cm,uv,w8,w7,f7,q4,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q5,q2]
   ·exfalso;linarith only[q4,q2]
   ·exfalso;linarith only[q5,q2]
   ·linarith only[hw,t8,ie,av,w1,her,gr,m5,uv,cm,w8,bone,w7,q3,q4,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w0:=h.q.he.1;have w3:=h.q.hv.1;have w6:=h.q.hc;have w8:=h.q.hi;have w9:=h.q.hr;have m0:=h.q.ha;have m5:=h.bi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w9;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q5|q5
    ·have q0:=q5
     have q1:=q5
     obtain ⟨q8,j2⟩:=mixCell
     obtain ⟨q6,f1⟩:=jetCell
     linarith only[hk,w0,m7,m0,q5,w6,m6,w3,w8,t9,av,bone,wax0,wax1,j2,lmu,f1,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
     ·have q1:=q5
      have q8:=q5
      obtain ⟨q6,f1⟩:=mixCell
      obtain ⟨q7,f4⟩:=jetCell
      linarith only[m7,hk,w8,q5,w6,m5,ie,t9,uv,bone,wax0,wax1,f1,lmu,w0,f4,bzero,hg]
     ·have q1:=q5
      have q8:=q5
      obtain ⟨q6,f1⟩:=mixCell
      obtain ⟨q7,f4⟩:=jetCell
      exfalso;linarith only[q7,q9,hg]
   ·rcases nu with q5|q5
    ·have q0:=q5
     have q1:=q5
     obtain ⟨q8,j2,j8,j5⟩:=mixCell
     obtain ⟨q6,f1,f9,g3⟩:=jetCell
     linarith only[hk,w0,m7,m0,w6,m6,w3,w8,t9,av,bone,wax3,wax0,hg,j5,q1,g3,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
     ·have q1:=q5
      have q8:=q5
      obtain ⟨q6,f1,f9,g3⟩:=mixCell
      obtain ⟨q7,f4,g6,g8⟩:=jetCell
      linarith only[m7,hk,w8,w6,m5,ie,t9,uv,bone,wax3,wax0,hg,g3,q8,w0,g8,bzero,wax1]
     ·have q1:=q5
      have q8:=q5
      obtain ⟨q6,f1,f9,g3⟩:=mixCell
      obtain ⟨q7,f4,g6,g8⟩:=jetCell
      exfalso;linarith only[q9,q7,hg]
   ·rcases nu with q5|q5
    ·have q0:=q5
     have q1:=q5
     obtain ⟨q8,j2,j8,j5⟩:=mixCell
     obtain ⟨q6,f1,f9,g3⟩:=jetCell
     linarith only[hk,w0,m7,m0,wax0,w6,m6,w3,w8,t9,av,bone,hg,q5,j5,lmu,g3,bzero,wax3]
    ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
     ·have q1:=q5
      have q8:=q5
      obtain ⟨q6,f1,f9,g3⟩:=mixCell
      obtain ⟨q7,f4,g6,g8⟩:=jetCell
      linarith only[m7,hk,w8,wax0,w6,m5,ie,t9,uv,bone,hg,q5,g3,lmu,w0,g8,bzero,wax3]
     ·have q1:=q5
      have q8:=q5
      obtain ⟨q6,f1,f9,g3⟩:=mixCell
      obtain ⟨q7,f4,g6,g8⟩:=jetCell
      exfalso;linarith only[q9,hg,q7]
   ·rcases nu with q5|q5
    ·have q0:=q5
     have q1:=q5
     obtain ⟨q8,j2,j8⟩:=mixCell
     obtain ⟨q6,f1,f9⟩:=jetCell
     linarith only[hk,re,m7,ie,q5,j0,m6,uk,w8,t9,av,bone,f9,cm,j8,lmu,w9,bzero,wax2]
    ·have q0:=q5
     have q1:=q5
     obtain ⟨q8,j2,j8⟩:=mixCell
     obtain ⟨q6,f1,f9⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q7|q7
     ·linarith only[m7,hk,w8,j0,m5,w0,ie,t9,ur,q7,f9,cm,j8,wax0,rv,bzero,wax2]
     ·linarith only[hk,h.q.hs,w0,q7,w8,j0,m5,w3,t9,bone,un,f9,cm,j8,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q5|q5
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·linarith only[hk,w0,m7,m0,q5,w8,m6,w3,cm,t9,av,bone,y2,hL,y,lmu3,q1,y3,q0,bzero,j0]
     ·linarith only[cm,hk,q1,m0,q5,m7,m6,w0,w3,w8,bone,y,t9,w9,lmu3,y2,av,y3,q0,bzero,j0]
    ·rcases nu with q1|q1
     ·linarith only[cm,hk,q0,ie,q5,m7,m6,w0,un,w8,bone,y2,t9,lmu3,w9,y,av,y3,q1,bzero,j0]
     ·linarith only[cm,hk,q0,ie,q5,m7,m6,re,uk,w8,bone,y2,t9,w9,y,q1,av,y3,lmu3,bzero,j0]
   ·rcases nearDiv53 nuq3 with q0|⟨q0,q9⟩
    ·rcases nu2 with q1|q1
     ·rcases nu with q8|q8
      ·linarith only[cm,hk,q5,m0,q1,m7,m6,bone,w3,w8,w0,t9,lmu2,y,y2,q8,av,y3,lmu3,bzero,j0]
      ·linarith only[cm,hk,q5,m0,q1,m7,m6,w0,w3,w8,bone,y,t9,q0,lmu2,y2,av,y3,q8,bzero,j0]
     ·rcases nu with q8|q8
      ·linarith only[cm,hk,q5,ie,q8,m7,m6,w0,un,w8,bone,y2,t9,lmu,q0,y,av,y3,q1,bzero,j0]
      ·linarith only[m7,hk,w8,q5,ie,m5,cm,t9,uv,bone,y2,q0,y,lmu3,q8,w0,y3,q1,bzero,j0]
    ·rcases nu2 with q1|q1
     ·rcases nu with q8|q8
      ·linarith only[q0,w0,lmu2,m0,q1,w8,m6,w3,cm,t9,av,bone,m7,y,y2,q8,y3,hk,bzero,j0]
      ·linarith only[cm,w9,q8,m0,q1,m7,m6,bone,lmu2,w8,w0,w3,t9,y,y2,av,y3,hk,bzero,j0]
     ·rcases nu with q8|q8
      ·linarith only[cm,w9,q1,m0,q8,m7,m6,w0,lmu,w8,bone,ie,t9,y,y2,av,y3,hk,bzero,j0]
      ·rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
       ·exfalso;linarith only[q6,j0]
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·rcases h.vCases with j1|⟨j1,f8,o4,o6,o5,t1⟩
         ·linarith only[hk,q0,w0,j1,h.q.hs,m5,w9,w8,t9,q7,f1,y2,ur,y,q8,y3,q1,bzero,j0]
         ·have vr:=hv j1
          linarith only[m7,q0,uv,hk,m5,w8,ie,t9,j1,q7,f1,y2,rv,y,q8,y3,q1,bzero,j0]
        ·linarith only[hk,q0,w0,q7,w8,h.q.hs,m5,ie,t9,bone,un,f1,y2,rv,y,q8,y3,q1,j0]
       ·linarith only[m7,q0,w8,f1,m5,w0,ie,t9,ur,bone,hk,y2,rv,y,q8,y3,q1,bzero,q6]
       ·linarith only[m7,q0,w8,f1,m5,w0,ie,t9,ur,bone,hk,y2,rv,y,q8,y3,q1,bzero,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m5:=h.bi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5⟩
  ·have oneAll:=mainBands73 (by decide) (one j0) (mainY j0) (mainJ j0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m6,w4,w3,m7,m0,wax0,hg]
   ·exfalso;linarith only[w3,m0,w4,wax0,m6,hw,m7,high.eq,hg]
   ·obtain ⟨q5,q4,j3⟩:=mixCell
    obtain ⟨q0,q9,j6⟩:=jetCell
    linarith only[hw,w3,bone,av,ie,m7,w6,m6,m0,hg,high.eq,t9,wax1,wax2,j3,j6,bzero,wax0]
   ·obtain ⟨q5,q4⟩:=mixCell
    obtain ⟨q0,q9⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (57) with q8|q8
     ·rcases step53 k (69) with q6|q6
      ·exfalso;linarith only[q6,high.eq,w4,w3,m0,m7,m6,hg,wax0]
      ·rcases step53 i (0) with q7|q7
       ·exfalso;linarith only[q7,high.eq,la,w3,m0,m6,w1,hg,q8,wax0]
       ·linarith only[ie,high.eq,la,m5,q7,w6,q6,w4,hg,t9,av,q1,w7,wax1,q4,q9,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,f1,f9,g3,y1⟩
      ·rcases h.highCash64 high with ⟨q7,f4⟩|q7|⟨q7,f4,g6,g8⟩|⟨q7,f4,g6,g8⟩
       ·exfalso;linarith only[q7,q6,q1]
       ·linarith only[q8,high.eq,w8,q7,j0,m5,wax0,t9,ie,q1,w0,w7,wax1,q4,q6,q9,bzero,cm]
       ·linarith only[wax0,f4,m7,ie,w6,m6,high.eq,hg,t9,w8,q1,w7,wax1,q4,w0,q9,bzero,q6]
       ·exfalso;linarith only[w4,high.eq,m7,w1,hw,m6,g6,hg,w3,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with q7|q7
       ·linarith only[hg,high.eq,q7,f9,uv,w6,m6,wax0,m7,w8,w3,q1,w7,wax1,q4,t9,q9,bzero]
       ·linarith only[q7,cm,m7,w0,j0,m5,wax0,uv,w8,w3,q1,w7,wax1,q4,t9,q9,bzero]
    ·linarith only[q1,high.eq,bone,m7,w0,w8,w6,m6,un,hg,t9,w3,w7,wax1,q4,q9,av,wax0]
   ·obtain ⟨q5,q4,j3,f3⟩:=mixCell
    obtain ⟨q0,q9,j6,j9⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·rcases step53 r (102) with q8|q8
     ·rcases splitGap53 h.q.hp (by decide) (50) with q6|q6
      ·exfalso;linarith only[m6,high.eq,w4,w3,m0,m7,q6,hg,w1,wax0]
      ·exfalso;linarith only[q8,q6,high.eq,m6,m0,w3,m7,hg,ie,wax0]
     ·rcases h.uCases with q6|⟨q6,f1,f9,g3,y1⟩
      ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
       ·rcases splitGap53 h.q.hp (by decide) (51) with j1|j1
        ·linarith only[w8,t9,m7,q6,cm,j0,m5,q7,j1,q8,q1,wax1,wax3,f3,j9,bzero,wax0]
        ·linarith only[cm,j1,t9,q6,w8,j0,m5,q7,w0,q1,wax1,wax3,f3,m7,j9,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with j1|j1
        ·exfalso;linarith only[w1,f4,j1,g8,hg,high.eq,wax0]
        ·linarith only[high.eq,h.pay.floor,j1,uv,w8,j0,m5,q7,ie,cm,q1,wax1,wax3,f3,f4,j9,bzero,wax0]
      ·rcases step53 k (77) with q7|q7
       ·linarith only[m7,w3,t9,um,q7,ie,w6,hg,m6,f9,high.eq,q1,wax1,wax3,f3,j9,bzero,wax0]
       ·linarith only[w0,q7,f1,f9,uv,w6,m5,t9,hg,high.eq,q1,wax1,wax3,f3,w8,j9,bzero,wax0]
    ·linarith only[m6,high.eq,m7,w0,w8,w6,q1,t9,hg,bone,un,w3,wax1,wax3,f3,j9,av,wax0]
   ·obtain ⟨q5,q4,j3⟩:=mixCell
    obtain ⟨q0,q9,j6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·rcases step53 r (89) with q8|q8
     ·linarith only[w3,m7,q8,m0,high.eq,w6,m6,t9,hg,ie,av,q1,w7,wax2,j3,j6,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,f1,f9,g3,y1⟩
      ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
       ·rcases step53 k (83) with j1|j1
        ·linarith only[ie,t9,w3,j1,j0,m6,cm,q8,m7,q6,q1,w7,wax2,j3,j6,bzero,wax0]
        ·linarith only[w0,w8,q8,q6,j0,m5,q7,cm,t9,j1,q1,w7,wax2,j3,j6,bzero,wax0]
       ·linarith only[ie,high.eq,w8,m7,f4,t9,w6,q7,m6,hg,q6,q1,w7,wax2,j3,j6,bzero,wax0]
      ·rcases step53 r (91) with q7|q7
       ·linarith only[high.eq,m7,f9,w3,w6,q7,ie,hg,m6,um,q1,w7,wax2,j3,t9,j6,bzero,wax0]
       ·linarith only[q7,w3,m7,uv,j0,cm,w8,w0,m5,q1,w7,wax2,j3,t9,j6,bzero,wax0]
    ·linarith only[m7,w8,bone,w0,high.eq,w6,m6,t9,hg,q1,un,w3,w7,wax2,j3,j6,av,wax0]
   ·rcases h.mains60 high with ⟨q5,q4⟩|⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3,g4⟩|⟨q5,q4,j3,f3,g4⟩
    ·rcases h.cash67 with q0|⟨q0,q9⟩
     ·exfalso;linarith only[q5,q0]
     ·obtain ⟨q1,j4,f0,_⟩:=mixCell
      obtain ⟨q8,j2,j8,_⟩:=jetCell
      linarith only[q4,cm,high.eq,ie,bone,j0,m5,lm,w0,high.w2,q5,av,wax1,wax2,f0,j8,w3,wax0]
    ·obtain ⟨q0,q9,j6,_⟩:=mixCell
     obtain ⟨q1,j4,f0,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with q8|q8
     ·rcases step53 p (373) with q6|q6
      ·exfalso;linarith only[f3,w3,w4,q4,q6,high.eq,j0,w1,q8,wax0]
      ·linarith only[av,j3,q8,m0,high.eq,w6,m5,hg,q6,w4,q5,w3,wax1,wax2,j6,f0,bzero,wax0]
     ·linarith only[f3,high.eq,w8,j3,ie,j0,m5,q4,cm,q5,ut,wax1,wax2,j6,q8,f0,bzero,wax0]
    ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
     ·obtain ⟨q1,j4,f0,_⟩:=mixCell
      obtain ⟨q8,j2,j8,_⟩:=jetCell
      linarith only[f3,cm,m0,lm,j0,m5,w1,q4,q0,q5,ut,wax1,wax2,f0,high.eq,j8,bzero,wax0]
     ·exfalso;linarith only[w8,j3,high.w2,w1,q0,q9]
    ·obtain ⟨q0,q9,j6,_⟩:=mixCell
     obtain ⟨q1,j4,f0,_⟩:=jetCell
     linarith only[f3,w3,cm,high.eq,lm,q4,j0,m5,w0,q5,ut,wax1,wax2,j6,ie,f0,bzero,wax0]
    ·obtain ⟨q0,q9,j6,_⟩:=mixCell
     obtain ⟨q1,j4,f0,_⟩:=jetCell
     linarith only[f3,w0,w3,q4,high.eq,j0,m5,cm,lm,q5,ut,wax1,wax2,j6,ie,f0,bzero,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,q4⟩|⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3,g4⟩|⟨q5,q4,j3,f3,g4⟩
     ·rcases h.cash67 with q0|⟨q0,q9⟩
      ·exfalso;linarith only[q5,q0]
      ·obtain ⟨q1,j4⟩:=mixCell
       obtain ⟨q8,j2⟩:=jetCell
       linarith only[q4,cm,high.eq,ie,bone,j0,m5,lm,w0,high.w2,q5,av,w7,y7,j4,j2,w3,wax0]
     ·obtain ⟨q0,q9⟩:=mixCell
      obtain ⟨q1,j4⟩:=jetCell
      linarith only[f3,high.eq,w3,q4,lm,w0,j0,m5,cm,q5,ut,w7,y7,q9,high.w2,j4,bzero,wax0]
     ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
      ·obtain ⟨q1,j4⟩:=mixCell
       obtain ⟨q8,j2⟩:=jetCell
       linarith only[f3,cm,m0,lm,j0,m5,w1,q4,q0,q5,ut,w7,y7,j4,high.eq,j2,bzero,wax0]
      ·exfalso;linarith only[w8,j3,high.w2,w1,q0,q9]
     ·obtain ⟨q0,q9⟩:=mixCell
      obtain ⟨q1,j4⟩:=jetCell
      linarith only[f3,w3,w0,high.eq,lm,j0,m5,q4,cm,q5,ut,w7,y7,q9,ie,j4,bzero,wax0]
     ·obtain ⟨q0,q9⟩:=mixCell
      obtain ⟨q1,j4⟩:=jetCell
      linarith only[f3,w3,cm,q4,w0,j0,m5,high.eq,lm,q5,ut,w7,y7,q9,ie,j4,bzero,wax0]
    ·rcases h.mains60 high with ⟨q5,q4⟩|⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3,g4⟩|⟨q5,q4,j3,f3,g4⟩
     ·rcases h.cash67 with q0|⟨q0,q9⟩
      ·exfalso;linarith only[q5,q0]
      ·obtain ⟨q1,j4⟩:=mixCell
       obtain ⟨q8,j2⟩:=jetCell
       linarith only[q4,cm,q5,ie,high.eq,j0,m5,bone,w0,high.w2,lm,av,w7,wax1,j4,j2,w3,ge8]
     ·obtain ⟨q0,q9⟩:=mixCell
      obtain ⟨q1,j4⟩:=jetCell
      linarith only[f3,high.eq,high.w2,q4,lm,w0,j0,m5,cm,w3,q5,ut,w7,wax1,q9,j4,bzero,ge8]
     ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
      ·obtain ⟨q1,j4⟩:=mixCell
       obtain ⟨q8,j2⟩:=jetCell
       linarith only[f3,w1,cm,m0,j0,m5,lm,q4,q0,q5,ut,w7,wax1,j4,high.eq,j2,bzero,ge8]
      ·exfalso;linarith only[high.w2,j3,w8,w1,q0,q9]
     ·obtain ⟨q0,q9⟩:=mixCell
      obtain ⟨q1,j4⟩:=jetCell
      linarith only[f3,lm,w0,high.eq,q4,j0,m5,w3,cm,q5,ut,w7,wax1,q9,ie,j4,bzero,ge8]
     ·obtain ⟨q0,q9⟩:=mixCell
      obtain ⟨q1,j4⟩:=jetCell
      linarith only[f3,w3,cm,q4,w0,j0,m5,high.eq,lm,q5,ut,w7,wax1,q9,ie,j4,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q5|⟨q5,q4⟩|q5
   ·linarith only[av,high.eq,la,f5,w8,q5,m6,w0,m7,t9,bone,w3,w7,y,y2,y3,bzero,j0]
   ·linarith only[m7,w8,av,f5,high.eq,w0,m6,t9,j0,w3,bone,un,q4,y,y2,y3,bzero,q5]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩|⟨q0,q9,j6,j9,f6⟩
    ·linarith only[q9,f5,w3,q0,w0,lm,high.w2,m5,ie,j0,bone,av,w7,y,y2,y3,high.eq,q5]
    ·linarith only[j9,w0,w3,f5,lm,high.eq,q9,m5,j0,q0,ut,w7,y,y2,high.w2,y3,bzero,q5]
    ·linarith only[j9,f5,j0,high.w5,high.w2,ut,m5,ie,w1,uv,q0,w7,y,y2,high.eq,y3,bzero,q5]
    ·linarith only[j9,lm,w3,high.eq,q9,j0,m5,f5,ie,w0,q0,ut,w7,y,y2,y3,bzero,q5]
    ·linarith only[j9,f5,w0,q9,ie,high.eq,j0,m5,w3,lm,q0,ut,w7,y,y2,y3,bzero,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q5|⟨q5,q4,j3⟩|q5
   ·linarith only[av,f5,la,q5,w8,high.eq,m6,w0,m7,t9,bone,w3,w7,y,y2,y3,bzero,j0]
   ·linarith only[t9,f5,w8,av,w0,high.eq,high.w2,m5,w3,m0,bone,m7,q4,y,y2,y3,bzero,j0]
   ·linarith only[q5,j0,w1,lm,ie,high.eq,h.pay.floor,m5,w3,cm,high.w2,av,bone,w7,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,w0,high.w2,f5,lm,m5,w8,m7,t9,bone,un,w7,y,y2,y3,bzero,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
private theorem CJet73x55geFarG64Psi73skipzx462a0n0sb {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G64Psi73skipzx462a0n0sb:JRulesB72 .z .skip 64 ⟨1584605498838288367612167746215610590920373478784,1584605498838288367612167746215610590920373478784,-2964999298453587585503507647117468318880555257280,514386943744454491779521704082151227451421272472,1196971308763176272400181206898664062251351389288,-1711358252507630764179702910980815289702772661760,56669737182780548923623529237988966926431206232,0,380597997133706445309055193011862453649094537458,2964999298453587585503507647117468318880555257280,36351235234729497572782889399078978399851077824,-454390440434118719659786117488487229998138472800,-1125618471351694800710239315942229137495667299713,0,146650118706535875769957926944957919353427679577,45107121436517333392023993868965138761023812288,12266266089214171768268863629509578343558865043⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w0:=h.q.he.1;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have w9:=h.q.hr;have m1:=h.q.hX;have m3:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f7,g2⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
   ·linarith only[q2,ue,w8,erz,w6,h.pay.pole.1,ezr,t9,q5,q3,f7,g2,bzero]
   ·linarith only[q2,re,erz,ezr,w6,w8,t9,bone,un,q3,f7,g2,q5]
  ·rcases h.noGPay with q5|⟨q5,q4⟩|q5
   ·linarith only[w3,ez,az,hz.hw,w6,q5,w4,t9,um,bone,w7,m1,q3,bzero,q2]
   ·linarith only[q4,hz.hw,w3,az,w9,w6,erz,w4,bone,ezr,w7,m1,q3,h.pay.floor,q2]
   ·rcases h.fix with q0|⟨q0,q9,j6⟩
    ·rcases h.zeros60 with ⟨q1,j4⟩|⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩
     ·exfalso;linarith only[q1,q0]
     ·linarith only[q5,m3,ez,ezr,q0,w6,j4,un,w0,w7,m1,q3,w8,bzero,q2]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,j2⟩|q8|q8|q8
      ·exfalso;linarith only[q8,q0]
      ·exfalso;linarith only[q8,j4]
      ·linarith only[j7,ezr,w0,erz,w6,hz.hw,q0,un,w7,m1,q3,q8,bzero,q2]
      ·linarith only[q8,erz,w4,w6,ezr,w9,w0,q0,ut,w7,m1,q3,m3,bzero,q2]
      ·linarith only[q8,erz,w3,w6,q0,m3,j2,ezr,un,w7,m1,q3,w0,bzero,q2]
      ·linarith only[q8,ut,w3,ezr,f0,w6,erz,w0,q0,w7,m1,q3,w4,bzero,q2]
      ·linarith only[q8,w4,un,w6,w0,erz,w3,ezr,q0,w7,m1,q3,m3,bzero,q2]
      ·linarith only[q8,w4,m3,erz,w3,w6,w0,un,q0,w7,m1,q3,ezr,bzero,q2]
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q8,q0]
      ·exfalso;linarith only[j4,q8]
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·rcases h.alignedZero73 q1 j4 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[w9,w0,erz,w6,ezr,q7,q0,w3,w7,m1,q3,j1,bzero,q2]
         ·linarith only[j1,ezr,m3,w0,w6,erz,w9,q0,ut,w7,m1,q3,w4,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[f4,w0,w9,w6,ezr,erz,q0,un,w7,m1,q3,j1,bzero,q2]
         ·linarith only[m3,f8,w9,w4,w6,ezr,erz,q0,ut,w7,m1,q3,w0,bzero,q2]
        ·linarith only[j7,q7,w0,w6,ezr,w9,erz,q0,un,w7,m1,q3,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,w0,erz,w6,ezr,j7,q0,un,w7,m1,q3,j1,bzero,q2]
         ·linarith only[j1,erz,w4,w6,ezr,m3,w0,q0,ut,w7,m1,q3,w9,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,j7,w0,w6,ezr,erz,q0,un,w7,m1,q3,j1,bzero,q2]
         ·linarith only[j1,w0,m3,erz,w6,ezr,w4,q0,ut,w7,m1,q3,w9,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[j7,vr,ez,erz,w6,w8,ut,uv,q0,w7,m1,q3,f1,bzero,q2]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f1⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j4,q6]
       ·linarith only[j7,erz,w8,ezr,w6,q8,q6,q0,w3,w7,m1,q3,w0,bzero,q2]
       ·linarith only[j7,f1,q8,un,w8,w6,w0,ezr,q0,w7,m1,q3,erz,bzero,q2]
       ·linarith only[j7,q6,q8,w8,w6,un,w3,ezr,q0,w7,m1,q3,erz,bzero,q2]
       ·linarith only[q6,q8,w0,ezr,w8,w6,j7,q0,un,w7,m1,q3,erz,bzero,q2]
       ·linarith only[q6,q8,w8,w0,f0,w6,un,ezr,q0,w7,m1,q3,erz,bzero,q2]
     ·linarith only[j7,q0,ut,f0,w6,erz,ezr,w3,w7,m1,q3,w4,bzero,q2]
     ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
      ·rcases h.neg hz with q6|⟨q6,f1⟩
       ·rcases h.alignedZero73 q1 j4 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[ezr,ut,w0,w6,q7,w9,q0,erz,w7,m1,q3,j1,bzero,q2]
         ·linarith only[m3,j1,ezr,w9,w6,w0,w4,q0,ut,w7,m1,q3,erz,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[f4,w9,w0,w6,ezr,erz,q0,un,w7,m1,q3,j1,bzero,q2]
         ·linarith only[f8,w9,m3,w0,w6,ezr,erz,q0,w3,w7,m1,q3,w4,bzero,q2]
        ·linarith only[j7,q7,re,q8,w6,erz,w9,q0,ut,w7,m1,q3,w4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,w0,erz,w6,ezr,j7,q0,un,w7,m1,q3,j1,bzero,q2]
         ·linarith only[j1,q8,re,w9,w6,erz,m3,q0,ut,w7,m1,q3,w4,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,w0,erz,w6,ezr,j7,q0,un,w7,m1,q3,j1,bzero,q2]
         ·linarith only[j1,ezr,w0,w9,w6,erz,m3,q0,ut,w7,m1,q3,w4,bzero,q2]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[q7,j4]
        ·linarith only[m3,q0,w8,re,ut,w6,q8,q7,w9,q6,w7,m1,q3,bzero,q2]
        ·linarith only[re,f4,w0,m3,w6,q6,w8,q8,q0,ut,w7,m1,q3,bzero,q2]
        ·linarith only[re,q7,w0,q6,w6,av,w8,q8,q0,un,w7,m1,q3,bzero,q2]
        ·linarith only[q7,w0,w8,q6,w6,m3,re,q8,q0,ut,w7,m1,q3,bzero,q2]
        ·linarith only[q7,w0,w8,q6,w6,m3,re,q8,q0,ut,w7,m1,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       linarith only[j7,q5,ez,w0,w6,w8,vr,uv,q0,w7,m1,q3,j2,bzero,q2]
     ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
      ·rcases h.alignedZero73 q1 j4 with ⟨q6,alignedPay⟩|⟨⟨q6,f1⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[erz,ut,w9,w6,q6,ezr,q0,w0,w7,m1,q3,q7,bzero,q2]
        ·linarith only[m3,q7,ezr,w9,w6,w0,w4,q0,ut,w7,m1,q3,erz,bzero,q2]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[f1,w9,w0,w6,ezr,erz,q0,un,w7,m1,q3,q7,bzero,q2]
        ·linarith only[f4,w9,m3,w0,w6,ezr,erz,q0,w3,w7,m1,q3,w4,bzero,q2]
       ·linarith only[j7,q6,w0,ezr,w6,erz,w9,q0,ut,w7,m1,q3,w4,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q6,erz,w0,w9,w6,ezr,j7,q0,un,w7,m1,q3,q7,bzero,q2]
        ·linarith only[q7,w9,re,q8,w6,erz,m3,q0,ut,w7,m1,q3,w4,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q6,erz,w0,w9,w6,ezr,j7,q0,un,w7,m1,q3,q7,bzero,q2]
        ·linarith only[q7,w9,w4,ezr,w6,erz,m3,q0,ut,w7,m1,q3,w0,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       linarith only[j7,q5,ez,w0,w6,w8,vr,uv,q0,w7,m1,q3,j2,bzero,q2]
    ·linarith only[j6,hz.hw,ez,az,w9,w6,erz,w4,bone,w7,m1,q3,ezr,q5,q2]
  ·linarith only[rb,hz.hw,ez,ut,w6,uv,w4,erz,bone,w7,m1,q3,ezr,q2]
  ·linarith only[rb,hz.hw,ez,ut,w6,uv,w4,erz,bone,w7,m1,q3,ezr,q2]
  ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
   try simp only[JSpec72,zSpec72] at jetCostZ
   rcases jetCostZ with ⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·linarith only[ez,kwz,w6,w8,uk,t9,uv,bone,w7,q4,q3,kz,bzero,q2]
   ·rcases h.vCases with q0|⟨q0,q9,j6,j9,f6,y5⟩
    ·rcases h.fix with q1|⟨q1,j4,f0⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q8|q8
      ·exfalso;linarith only[kwz,q8,w3,ez,q2]
      ·linarith only[q1,q8,q0,w6,h.b0,h.so,w8,t9,ut,w7,m1,q3,h.q.he.2,bzero,q5]
     ·rcases h.uCases with q8|⟨q8,j2,j8,j5,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with q6|q6
       ·exfalso;linarith only[kwz,w3,q6,ez,q2]
       ·linarith only[q8,q6,q0,w6,h.b0,h.so,w8,t9,bone,w7,m1,q3,h.q.he.2,bzero,q5]
      ·rcases h.cash67 with q6|⟨q6,f1⟩
       ·exfalso;linarith only[q1,q6]
       ·linarith only[uk,kwz,f0,w6,bone,q0,av,bzero,h.q.he.2,w7,m1,q3,q8,f1,q2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q1|⟨q1,j4⟩
     ·linarith only[ez,f6,w8,w6,h.b0,h.so,t9,uv,q1,w7,m1,q3,q0,bzero,q2]
     ·linarith only[ez,w8,w6,kz,j4,t9,q0,f6,uv,w7,m1,q3,bzero,q2]
   ·linarith only[ez,kwz,w6,w8,uk,t9,uv,bone,w7,m1,q3,kz,bzero,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w0:=h.q.he.1;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f7⟩|⟨q2,q3,f7⟩|⟨q2,q3⟩
  ·rcases hf with q5|q5
   ·rcases CJet73x55geFarG64Psi73skipzx462a0n0sb more with q0|q0|q0
    ·linarith only[q0,ie,w8,w6,h.b0,w0,q5,t9,uv,bone,w7,m1,q3,h.so,bzero,hg]
    ·linarith only[q0,h.so,q5,w8,av,w6,h.b0,ie,t9,uv,bone,w7,m1,q3,w0,bzero,hg]
    ·linarith only[q0,ie,w8,w6,h.b0,w0,q5,t9,uv,bone,w7,m1,q3,h.so,bzero,hg]
   ·linarith only[q2,q5,ie,h.so,w8,w6,h.b0,w0,av,t9,bone,un,w7,m1,q3,bzero,hg]
  ·rcases h.far1 hg more q2 with q5|q5
   ·linarith only[h.so,q2,w8,her,gr,h.b0,ie,t9,uv,bone,w7,q5,q3,w0,bzero,cm]
   ·linarith only[q2,w8,gr,ie,h.b0,w0,cm,t9,uv,bone,w7,m1,q3,h.so,bzero,q5]
  ·linarith only[t9,h.so,ie,her,gr,h.b0,w0,w8,uv,bone,w7,m1,f7,w6,bzero,q2]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,bone,cm,uv,w8,w7,m1,f7,h.q.he.2,bzero,q2]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,uv,cm,w8,bone,w7,m1,q3,h.q.he.2,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w0:=h.q.he.1;have w6:=h.q.hc;have w8:=h.q.hi;have w9:=h.q.hr;have m0:=h.q.ha;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w9;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost cost jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*64≤L ∧ L<4*64) ∨ 6*64≤L:=by
     have hh:=jlog rfl j0
     clear * - hh
     omega
   simp only[JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q5|q5
    ·linarith only[hk,w0,m7,m0,q5,w6,m6,ie,w8,t9,av,bone,xmu,w9,wax1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
     ·have q1:=q5
      linarith only[hk,w8,q5,w6,m6,w0,ie,t9,uv,bone,wax0,hX,wax1,lmu,m7,bzero,hg]
     ·have q1:=q5
      exfalso;linarith only[q9,wax0,hg]
   ·rcases nu with q5|q5
    ·linarith only[hk,w0,m7,m0,q5,w6,m6,ie,w8,t9,av,bone,wax3,lmu,hg,xmu,bzero,w9]
    ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
     ·have q1:=q5
      linarith only[hk,w8,q5,w6,m6,w0,ie,t9,uv,bone,wax3,wax0,hg,xmu,m7,bzero,wax1]
     ·have q1:=q5
      exfalso;linarith only[q9,wax0,hg]
   ·rcases nu with q5|q5
    ·linarith only[hk,w0,m7,m0,w9,w6,m6,ie,w8,t9,av,bone,hg,q5,xmu,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
     ·have q1:=q5
      rcases h.fix with q8|⟨q8,j2,j8⟩
      ·linarith only[hk,w8,wax0,w6,m6,ut,ie,t9,uv,q8,hg,q5,xmu,lmu,m7,bzero,wax3]
      ·rcases step53 k (10) with q6|q6
       ·linarith only[hk,m7,q6,wax2,lmu,m6,uv,ie,t9,h.q.hv.1,q0,cm,q5,xmu,bone,bzero,wax3]
       ·rcases h.cash67 with q7|⟨q7,f4⟩
        ·exfalso;linarith only[q8,q7]
        ·linarith only[bone,hk,j2,f4,ie,wax0,w6,av,w8,um,cm,q5,xmu,lmu,q6,bzero,wax3]
     ·have q1:=q5
      exfalso;linarith only[q9,wax0,hg]
   ·rcases nu with q5|q5
    ·linarith only[hk,w0,m7,m0,q5,w6,m6,ie,w8,t9,av,bone,w9,hg,xmu,lmu,bzero,wax2]
    ·have q0:=q5
     rcases jlz with q1|⟨q1,j4⟩|q1
     ·exfalso;linarith only[q1,wax0]
     ·exfalso;linarith only[j4,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
      ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
       ·linarith only[h.q.hK,hk,w0,q6,j0,w9,w8,t9,q8,wax1,cm,q1,ur,bzero,wax2]
       ·have vr:=hv q6
        linarith only[m7,hk,uv,j0,m6,w8,ie,t9,q6,q8,wax1,cm,q1,rv,bzero,wax2]
      ·linarith only[h.q.hK,hk,w0,q8,w8,j0,ie,t9,bone,ur,wax1,cm,q1,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q5|q5
   ·rcases nu with q0|q0
    ·linarith only[hk,w0,m7,m0,q5,w8,m6,ie,cm,t9,av,bone,y,hX,xmu3,lmu3,q0,bzero,j0]
    ·linarith only[cm,hk,q0,m0,q5,m7,m6,w0,ie,w9,bone,y,w8,t9,xmu3,av,lmu3,bzero,j0]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,w8,q5,m0,q0,m7,m6,w0,ie,xmu3,bone,t9,lmu,y,av,xmu,bzero,j0]
    ·rcases nearDiv53 nuq3 with q1|⟨q1,j4⟩
     ·linarith only[hk,w8,q5,ie,m6,w0,cm,t9,uv,bone,y,q1,xmu3,lmu3,m7,q0,bzero,j0]
     ·rcases h.bucket hg with q8|⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2⟩
      ·exfalso;linarith only[q8,j0]
      ·linarith only[m7,q1,w8,xmu3,hk,m6,w0,ie,t9,ur,bone,j4,j2,rv,y,q0,bzero,j0]
      ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
       ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
        ·linarith only[h.q.hK,q1,w0,q7,j2,xmu3,w9,uk,t9,q6,j4,hk,ur,y,q0,bzero,q8]
        ·have vr:=hv q7
         linarith only[m7,q1,j2,xmu3,m6,w8,ie,t9,uv,q6,j4,hk,rv,y,q7,q0,bzero,q8]
       ·linarith only[h.q.hK,q1,q6,w8,j2,xmu3,w0,ie,t9,bone,ur,j4,hk,rv,y,q0,q8]
      ·linarith only[m7,q1,w8,j2,xmu3,m6,w0,ie,t9,ur,bone,j4,hk,rv,y,q0,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5⟩
  ·have jlz : L<0 ∨ (2*64≤L ∧ L<4*64) ∨ 6*64≤L:=by
     have hh:=jlog rfl j0
     clear * - hh
     omega
   have extraJ:=mainJ j0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY j0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·rcases step53 r (57) with q0|q0
     ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,q0,hg,h.pay.pos,av,q5,h.q.hL,h.q.hX,wax1,bzero,wax0]
     ·rcases h.uCases with q1|⟨q1,j4,f0,j7,g7⟩
      ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
       ·rcases step53 k (35) with q6|q6
        ·linarith only[h.pay.pos,h.q.hv.1,h.so,q1,q6,q0,j0,h.b0,ie,cm,q5,h.q.hL,h.q.hX,wax1,bzero,wax0]
        ·linarith only[cm,q0,h.q.hi,q5,h.pay.pos,j0,q6,q8,h.q.ha,high.eq,q1,h.q.hL,h.q.hX,wax1,bzero,ie]
       ·linarith only[q8,h.so,hg,q1,h.q.hi,h.pay.pos,h.q.hc,h.b0,j2,wax0,high.eq,q5,h.q.hL,h.q.hX,wax1,bzero,ie]
      ·rcases step53 r (59) with q8|q8
       ·linarith only[h.pay.pos,h.so,q8,um,ie,h.q.hc,h.b0,wax0,f0,hg,high.eq,q5,h.q.hL,h.q.hX,wax1,h.q.hv.1,bzero]
       ·linarith only[h.q.he.1,q8,q5,cm,uv,j0,h.b0,wax0,h.so,h.q.hi,j4,h.q.hL,h.q.hX,wax1,h.pay.pos,bzero]
    ·rcases step53 r (57) with q0|q0
     ·linarith only[q5,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,av,hg,h.pay.pos,h.q.hv.1,ie,h.q.hL,h.q.hX,wax1,q0,wax0]
     ·rcases h.vCases with q1|⟨q1,j4,f0,j7,g7,o7⟩
      ·rcases h.uCases with q8|⟨q8,j2,j8,j5,g5⟩
       ·rcases step53 k (35) with q6|q6
        ·linarith only[q5,bone,h.so,q8,q6,q0,j0,h.b0,ie,cm,h.pay.pos,h.q.hL,h.q.hX,wax1,h.q.hv.1,wax0]
        ·linarith only[cm,q0,h.q.hi,q8,h.pay.pos,q5,j0,q6,q1,h.q.ha,high.eq,bone,h.q.hL,h.q.hX,wax1,ie]
       ·linarith only[h.q.hi,h.so,um,q1,wax0,h.q.hc,h.b0,q5,j8,hg,high.eq,h.pay.pos,h.q.hL,h.q.hX,wax1,bone,h.q.he.1]
      ·exfalso;linarith only[q5,un,g7]
   ·linarith only[ie,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,av,h.pay.pos,hg,bone,un,wax1,wax2,wax3,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q1|q1
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,q1,h.q.ha,high.eq,h.b0,hg,wax0]
      ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
       ·rcases h.uCases with q6|⟨q6,f1,f9,g3,y1⟩
        ·linarith only[q1,high.eq,h.pay.pos,q6,la,h.q.hc,h.b0,q8,q0,hg,av,q5,h.q.hL,wax1,wax2,bzero,wax0]
        ·exfalso;linarith only[h.q.he.2,high.eq,h.so,f9,h.q.hv.1,h.b0,hg,q0,h.q.hv.2,wax0]
       ·exfalso;linarith only[h.q.he.2,high.eq,j2,j5,hg,q0,wax0]
     ·rcases h.uCases with q1|⟨q1,j4,f0,j7,g7⟩
      ·linarith only[q0,ie,j0,cm,h.b0,h.pay.pos,h.q.he.1,h.q.hi,h.so,q5,h.q.hL,wax1,wax2,q1,bzero,wax0]
      ·rcases step53 r (46) with q8|q8
       ·exfalso;linarith only[h.b0,high.eq,h.so,f0,ie,q8,q0,h.q.hv.1,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with q6|q6
        ·linarith only[h.pay.pos,j4,h.so,q8,j0,uv,cm,h.q.hi,h.b0,q5,h.q.hL,wax1,wax2,q6,bzero,wax0]
        ·linarith only[q6,j4,uv,cm,j0,h.q.hi,h.q.he.1,h.so,h.b0,q5,h.q.hL,wax1,wax2,h.pay.pos,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q1|q1
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.ha,high.eq,hg,h.b0,q1,wax0]
      ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
       ·linarith only[q1,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,q8,q0,q5,av,bone,h.q.hL,wax1,wax2,hg,wax0]
       ·exfalso;linarith only[q5,g5,un]
     ·rcases h.uCases with q1|⟨q1,j4,f0,j7,g7⟩
      ·linarith only[q0,wax0,q5,j0,bone,h.b0,h.pay.pos,h.q.he.1,h.q.hi,ie,h.q.hL,wax1,wax2,q1,cm,h.so]
      ·linarith only[h.b0,high.eq,h.so,f0,h.q.hi,h.q.hc,h.q.he.1,h.pay.pos,q5,q1,bone,h.q.hL,wax1,wax2,hg,uv,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,h.q.hi,lm,ie,high.eq,j0,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,ie,lm,h.q.hi,high.eq,j0,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.he.1,f5,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,f5,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.he.1,h.q.hi,f5,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G512Psi73psiex403a0n0R:JRulesB72 .e .psi 512 ⟨394833052804360029651689097216,394833052804360029651689097216,-538941160509266080580027356160,84929358016727169092071938040,308131106409259861213709330440,-393060464425987030305781268480,-62723926444924880528081978376,0,14536358492573077281099002985,22188507416060522189134748672,9589078430690866410082779136,-117460410634816291278431859200,-171968182360293047748544261736,0,17007474770887695500600974352,0,1404066517028283625144921696⟩ 11468782060146369256585729506 5622248065652374395080423007:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have w9:=h.q.hr;have m3:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f7,g2⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4,j3,f3⟩|⟨q5,q4,j3,f3,g4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[q2,ue,w8,w3,erz,w6,ezr,t9,q1,q3,g2,f3,j9,bzero]
     ·linarith only[q2,re,erz,ezr,w6,w8,t9,bone,un,q3,g2,f3,j9,q1]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[q2,ue,w8,w3,erz,w6,ezr,t9,q1,q3,g2,f3,f6,bzero]
     ·linarith only[q2,re,erz,ezr,w6,w8,t9,bone,un,q1,q3,g2,f3,f6]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[q2,ue,w8,w3,erz,w6,ezr,t9,q1,q3,g2,g4,j9,bzero]
     ·linarith only[q2,re,erz,ezr,w6,w8,t9,bone,un,q1,q3,g2,g4,j9]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[q2,ue,w8,w3,erz,w6,ezr,t9,q1,q3,g2,g4,f6,bzero]
     ·linarith only[q2,re,erz,ezr,w6,w8,t9,bone,un,q1,q3,g2,g4,f6]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4⟩|⟨q5,q4,j3⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9⟩|⟨q0,q9,j6⟩
    ·rcases h.zeros60 with ⟨q1,j4⟩|⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩
     ·linarith only[j4,hz.hw,ez,az,w9,w6,erz,w4,bone,ezr,w7,q3,q4,q9,t8,q2]
     ·linarith only[rb,m3,ez,ezr,w4,w6,j4,q1,ut,w7,q3,q4,w3,q9,bzero,q2]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,j2⟩|q8|q8|q8
      ·exfalso;linarith only[q8,q1]
      ·exfalso;linarith only[j4,q8]
      ·linarith only[j7,ezr,w3,erz,w6,hz.hw,f0,q1,un,w7,q3,q4,q8,q9,bzero,q2]
      ·linarith only[q8,erz,w4,w6,hz.hw,w9,w0,q1,ut,w7,q3,q4,m3,q9,bzero,q2]
      ·linarith only[q8,un,erz,w6,ezr,m3,w4,q1,w9,w7,q3,q4,w0,q9,bzero,q2]
      ·linarith only[q8,w3,ezr,f0,w6,erz,w0,q1,ut,w7,q3,q4,w4,q9,bzero,q2]
      ·linarith only[q8,q1,w3,w9,w6,w0,erz,ezr,w4,w7,q3,q4,m3,q9,bzero,q2]
      ·linarith only[q8,q1,m3,erz,w4,w6,w0,w3,w9,w7,q3,q4,ezr,q9,bzero,q2]
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q8,q1]
      ·exfalso;linarith only[j4,q8]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f1⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q1]
       ·exfalso;linarith only[j4,q6]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q7,q1]
        ·exfalso;linarith only[j4,q7]
        ·linarith only[j7,w9,w0,erz,w6,ezr,q7,q1,w3,w7,q3,q4,q6,q9,bzero,q2]
        ·linarith only[j7,f4,w0,w9,w6,ezr,erz,q1,w3,w7,q3,q4,q6,q9,bzero,q2]
        ·linarith only[j7,q7,w0,w9,w6,ezr,erz,q1,w3,w7,q3,q4,q6,q9,bzero,q2]
        ·linarith only[q7,w9,w0,erz,w6,ezr,j7,q1,w3,w7,q3,q4,q6,q9,bzero,q2]
        ·linarith only[q7,w9,j7,w0,w6,ezr,erz,q1,w3,w7,q3,q4,q6,q9,bzero,q2]
       ·linarith only[q6,w0,w3,w9,w6,w4,m3,q1,ut,w7,q3,q4,erz,q9,bzero,q2]
       ·linarith only[m3,f1,erz,w6,ut,w4,re,w3,q1,w7,q3,q4,w9,q9,bzero,q2]
       ·linarith only[q6,erz,j7,w6,ut,w4,re,ezr,q1,w7,q3,q4,w9,q9,bzero,q2]
       ·linarith only[q6,erz,w0,w4,w6,ut,m3,w3,q1,w7,q3,q4,w9,q9,bzero,q2]
       ·linarith only[q6,erz,m3,w0,w6,ut,w4,w3,q1,w7,q3,q4,w9,q9,bzero,q2]
      ·linarith only[j7,q8,erz,ezr,w6,w8,q1,un,h.q.he.2,w7,q3,q4,w3,q9,bzero,q2]
     ·linarith only[j7,w4,w3,f0,w6,erz,ez,q1,ut,w7,q3,q4,w9,q9,bzero,q2]
     ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
      ·rcases h.noGPay with q6|⟨q6,f1⟩|q6
       ·exfalso;linarith only[h.so,hz.hw,w0,q6,w4,h.b0,az,w3,q2]
       ·exfalso;linarith only[q6,q1]
       ·rcases h.alignedZero73 q1 j4 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[j7,q1,w0,ezr,w6,hz.hw,q7,erz,w9,w7,q3,q4,j1,q9,bzero,q2]
         ·linarith only[m3,j1,ez,w3,w6,w0,w9,q1,ut,w7,q3,q4,erz,q9,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[f4,erz,q7,w0,w6,w9,ezr,q1,w3,w7,q3,q4,j1,q9,bzero,q2]
         ·linarith only[f8,erz,w9,w0,w6,m3,ezr,q1,w3,w7,q3,q4,w4,q9,bzero,q2]
        ·linarith only[j7,q7,w0,w4,w6,erz,w9,hz.hw,q1,ut,w7,q3,q4,q9,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,w0,erz,w6,ezr,j7,q1,w3,w7,q3,q4,j1,q9,bzero,q2]
         ·linarith only[j1,w9,w3,w4,w6,erz,m3,hz.hw,q1,ut,w7,q3,q4,q9,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w9,j7,w0,w6,ezr,erz,q1,w3,w7,q3,q4,j1,q9,bzero,q2]
         ·linarith only[j1,w9,m3,w3,w6,erz,w4,hz.hw,q1,ut,w7,q3,q4,q9,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       rcases h.noGPay with q6|⟨q6,f1⟩|q6
       ·exfalso;linarith only[vw,vr,w4,f0,q8,w0,q6,q2]
       ·exfalso;linarith only[q6,q1]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q7,q1]
        ·exfalso;linarith only[q7,j4]
        ·linarith only[j7,w8,ez,ezr,w6,vr,q7,un,q1,w7,q3,q4,j2,q9,bzero,q2]
        ·linarith only[j7,f4,ve,ez,w6,vr,w8,uv,q1,w7,q3,q4,j2,q9,bzero,q2]
        ·linarith only[j7,q7,ez,vr,w6,w8,av,uv,q1,w7,q3,q4,j2,q9,bzero,q2]
        ·linarith only[q7,vr,ez,av,w6,w8,j7,uv,q1,w7,q3,q4,j2,q9,bzero,q2]
        ·linarith only[q7,j7,ez,w6,w8,av,j2,uv,q1,w7,q3,q4,vr,q9,bzero,q2]
     ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
      ·rcases h.noGPay with q6|⟨q6,f1⟩|q6
       ·exfalso;linarith only[h.so,hz.hw,w0,q6,w4,h.b0,az,w3,q2]
       ·exfalso;linarith only[q6,q1]
       ·rcases h.alignedZero73 q1 j4 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[j7,q1,w0,ezr,w6,q7,erz,w9,hz.hw,w7,q3,q4,j1,q9,bzero,q2]
         ·linarith only[m3,j1,ez,w3,w6,w0,w9,q1,ut,w7,q3,q4,erz,q9,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f8⟩
         ·linarith only[j7,f4,w0,w9,w6,ezr,erz,q1,w3,w7,q3,q4,j1,q9,bzero,q2]
         ·linarith only[f8,w0,w9,m3,w6,ezr,erz,q1,w3,w7,q3,q4,w4,q9,bzero,q2]
        ·linarith only[j7,q7,hz.hw,w9,w6,erz,w4,q1,ut,w7,q3,q4,w0,q9,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,erz,w0,w9,w6,ezr,j7,q1,w3,w7,q3,q4,j1,q9,bzero,q2]
         ·linarith only[j1,w4,hz.hw,w9,w6,erz,m3,q1,ut,w7,q3,q4,w3,q9,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q7,w0,j7,w9,w6,ezr,erz,q1,w3,w7,q3,q4,j1,q9,bzero,q2]
         ·linarith only[j1,hz.hw,m3,w9,w6,erz,w4,q1,ut,w7,q3,q4,w3,q9,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       rcases h.noGPay with q6|⟨q6,f1⟩|q6
       ·exfalso;linarith only[vw,vr,w4,f0,q8,w0,q6,q2]
       ·exfalso;linarith only[q6,q1]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q7,q1]
        ·exfalso;linarith only[q7,j4]
        ·linarith only[j7,w8,ve,ezr,w6,q1,q7,vr,un,w7,q3,q4,j2,q9,bzero,q2]
        ·linarith only[j7,f4,ez,vr,w6,w8,ve,uv,q1,w7,q3,q4,j2,q9,bzero,q2]
        ·linarith only[j7,q7,ez,vr,w6,w8,av,uv,q1,w7,q3,q4,j2,q9,bzero,q2]
        ·linarith only[q7,av,ez,vr,w6,w8,j7,uv,q1,w7,q3,q4,j2,q9,bzero,q2]
        ·linarith only[q7,ez,j7,vr,w6,w8,av,uv,q1,w7,q3,q4,j2,q9,bzero,q2]
    ·rcases h.zeros60 with ⟨q1,j4⟩|⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩
     ·linarith only[hz.hw,ez,az,w9,w6,erz,w4,bone,ezr,j4,w7,q3,q4,j6,t8,q2]
     ·linarith only[m3,ez,ezr,w4,w6,j4,q1,ut,rb,w7,q3,q4,w3,j6,bzero,q2]
     ·linarith only[erz,w3,w4,w6,hz.hw,w9,q1,ut,j7,w7,q3,q4,m3,j6,bzero,q2]
     ·linarith only[ezr,w3,erz,w6,ez,h.q.he.2,q1,un,j7,w7,q3,q4,m3,j6,bzero,q2]
     ·linarith only[w4,w3,f0,w6,erz,ez,q1,ut,j7,w7,q3,q4,w9,j6,bzero,q2]
     ·linarith only[rb,ez,ezr,w4,w6,m3,q1,ut,j7,w7,q3,q4,w8,j6,bzero,q2]
     ·linarith only[rb,ez,ezr,w4,w6,m3,q1,un,j7,w7,q3,q4,w8,j6,bzero,q2]
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9⟩|⟨q0,q9,j6⟩
    ·linarith only[hz.hw,ezr,w6,w3,w4,um,bone,rb,w7,q3,j3,ez,q9,bzero,q2]
    ·linarith only[hz.hw,ezr,w6,w3,w4,um,bone,rb,w7,q3,j3,ez,j6,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9⟩
    ·rcases h.zeros60 with ⟨q1,j4⟩|⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩
     ·linarith only[j4,hz.hw,ez,az,w9,w6,erz,w4,bone,ezr,w7,q3,q4,q9,t8,q2]
     ·linarith only[rb,m3,ez,ezr,w4,w6,j4,q1,ut,w7,q3,q4,w3,q9,bzero,q2]
     ·linarith only[j7,erz,w3,w4,w6,hz.hw,w9,q1,ut,w7,q3,q4,m3,q9,bzero,q2]
     ·linarith only[j7,ezr,w3,erz,w6,ez,h.q.he.2,q1,un,w7,q3,q4,m3,q9,bzero,q2]
     ·linarith only[j7,w4,w3,f0,w6,erz,ez,q1,ut,w7,q3,q4,w9,q9,bzero,q2]
     ·linarith only[j7,rb,ez,ezr,w4,w6,m3,q1,ut,w7,q3,q4,w8,q9,bzero,q2]
     ·linarith only[j7,rb,ez,ezr,w4,w6,m3,q1,un,w7,q3,q4,w8,q9,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9⟩
    ·linarith only[rb,hz.hw,ezr,w6,w3,w4,um,bone,w7,q3,q4,ez,q9,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·linarith only[ez,kwz,w6,w8,uk,t9,uv,bone,w7,q3,j3,kz,j6,bzero,q2]
    ·linarith only[ez,kwz,w6,w8,uk,t9,uv,bone,w7,q3,j3,kz,j6,bzero,q2]
    ·exfalso;linarith only[q5,q0]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·linarith only[ez,kwz,w6,w8,uk,t9,uv,bone,w7,q3,j3,kz,j6,bzero,q2]
    ·linarith only[ez,kwz,w6,w8,uk,t9,uv,bone,w7,q3,j3,kz,j6,bzero,q2]
    ·exfalso;linarith only[q5,q0]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q0,q9,j6⟩|⟨q0,q9,j6⟩|⟨q0,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·exfalso;linarith only[q0,q5]
    ·linarith only[ez,kwz,w6,w8,uk,t9,uv,bone,w7,q3,q4,kz,q9,bzero,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.floor;have t9:=h.pay.pos;have w1:=h.q.he.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f7⟩|⟨q2,q3,f7⟩|⟨q2,q3⟩
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·rcases hf with q0|q0
    ·linarith only[w8,q0,w1,h.q.hK,w6,h.q.hv.2,t9,bone,w7,q3,q4,uv,jetCost,bzero,hg]
    ·linarith only[q2,q0,w1,h.so,h.q.ha,w6,h.b0,w8,un,t9,av,bone,w7,q3,q4,jetCost,bzero,hg]
   ·rcases hf with q0|q0
    ·linarith only[h.so,q5,w1,w8,h.q.hv.2,w6,h.b0,q0,t9,uv,bone,w7,q3,j3,jetCost,bzero,hg]
    ·linarith only[h.so,q2,w1,h.q.hv.1,w8,w6,h.b0,av,q0,t9,bone,un,w7,q3,j3,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q5]
   ·exfalso;linarith only[q2,q5]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q2,q5]
   ·rcases hf with q0|q0
    ·linarith only[h.so,q2,h.q.hv.2,w8,w6,h.b0,w1,q0,t9,uv,bone,w7,q3,j3,jetCost,bzero,hg]
    ·linarith only[h.so,q2,w1,h.q.hv.1,w8,w6,h.b0,av,q0,t9,bone,un,w7,q3,j3,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q5]
   ·exfalso;linarith only[q2,q5]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q5,q2]
   ·exfalso;linarith only[q4,q2]
   ·linarith only[t9,h.so,ie,w1,her,gr,h.b0,cm,w8,uv,bone,q4,f7,j3,jetCost,bzero,q2]
   ·linarith only[hw,t8,ie,w1,her,gr,av,cm,w8,uv,bone,w7,f7,q4,jetCost,bzero,q5]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q5,q2]
   ·exfalso;linarith only[q4,q2]
   ·exfalso;linarith only[q5,q2]
   ·linarith only[hw,t8,ie,av,w1,her,gr,bone,cm,uv,w8,w7,f7,q4,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j3⟩|⟨q5,q4,j3⟩|⟨q5,q4⟩
   ·exfalso;linarith only[q5,q2]
   ·exfalso;linarith only[q4,q2]
   ·exfalso;linarith only[q5,q2]
   ·linarith only[hw,t8,ie,av,w1,her,gr,uv,cm,w8,bone,w7,q3,q4,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.pay.pos;have w1:=h.q.he.2;have w4:=h.q.hv.2;have w6:=h.q.hc;have w8:=h.q.hi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q5,q4⟩:=mixCell
    obtain ⟨q0,q9⟩:=jetCell
    rcases nu with q1|q1
    ·linarith only[hk,w8,m7,h.q.ha,q1,w6,m6,w1,un,t9,av,bone,q0,wax1,q4,q9,lmu,bzero,hg]
    ·linarith only[m7,hk,w4,w8,q1,w6,m6,w1,t9,uv,bone,q0,wax1,q4,q9,lmu,bzero,hg]
   ·obtain ⟨q5,q4,j3,f3⟩:=mixCell
    obtain ⟨q0,q9,j6,j9⟩:=jetCell
    rcases nu with q1|q1
    ·linarith only[hk,w8,m7,h.q.ha,q1,w6,m6,w1,un,t9,av,bone,wax3,q0,hg,f3,j9,bzero,wax1]
    ·linarith only[m7,hk,w4,w8,q1,w6,m6,w1,t9,uv,bone,wax3,q0,hg,f3,j9,bzero,wax1]
   ·obtain ⟨q5,q4,j3,f3⟩:=mixCell
    obtain ⟨q0,q9,j6,j9⟩:=jetCell
    rcases nu with q1|q1
    ·linarith only[hk,w8,m7,h.q.ha,q0,w6,m6,w1,un,t9,av,bone,hg,q1,f3,j9,lmu,bzero,wax3]
    ·linarith only[m7,hk,w4,w8,q0,w6,m6,w1,t9,uv,bone,hg,q1,f3,j9,lmu,bzero,wax3]
   ·obtain ⟨q5,q4,j3⟩:=mixCell
    obtain ⟨q0,q9,j6⟩:=jetCell
    rcases nu with q1|q1
    ·linarith only[hk,w8,m7,rv,q1,j0,m6,w1,ue,t9,av,bone,j6,cm,j3,re,lmu,bzero,wax2]
    ·have q8:=q1
     have q6:=q1
     rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
     ·rcases nearDiv53 nuq with j1|⟨j1,f8⟩
      ·linarith only[m7,hk,w4,q7,q1,j0,m6,w1,t9,bone,j6,cm,j3,wax0,j1,um,bzero,wax2]
      ·have f2:=j1
       have g0:=f8
       have y4:=j1
       have o2:=f8
       rcases splitGap53 h.modT (by decide) (0) with g1|g1
       ·rcases h.fix with g9|⟨g9,t0,t3⟩
        ·rcases step53 k (0) with o0|o0
         ·linarith only[hk,re,q7,o0,m6,j0,h.q.hs,m7,t9,ut,j6,cm,j3,wax0,g9,bzero,wax2]
         ·linarith only[hk,q7,ue,j0,w8,t9,w1,j6,cm,j3,wax0,o0,g9,bzero,wax2]
        ·rcases h.cash67 with o0|⟨o0,t2⟩
         ·exfalso;linarith only[o0,g9]
         ·rcases splitGap53 h.q.hp (by decide) (0) with o8|o8
          ·linarith only[hk,o8,w1,j0,uv,t2,g1,av,j6,cm,j3,wax0,g9,uk,ur,bzero,wax2]
          ·linarith only[m7,q7,um,g1,j0,m6,hk,t9,w1,j6,cm,j3,wax0,w8,o8,bzero,wax2]
       ·rcases step53 k (0) with g9|g9
        ·linarith only[re,w8,q7,hk,j0,m6,m7,t9,bone,uk,j6,cm,j3,wax0,g1,g9,wax2]
        ·linarith only[hk,re,bone,q7,j0,w8,t9,g9,ue,j6,cm,j3,wax0,g1,w1,wax2]
     ·have vr:=hv q7
      rcases nearDiv53 nuq with j1|⟨j1,f8⟩
      ·linarith only[m7,hk,w4,q1,j0,m6,w8,w1,t9,uv,y0,j6,cm,j3,wax0,j1,bzero,wax2]
      ·have f2:=j1
       have g0:=f8
       have y4:=j1
       have o2:=f8
       rcases splitGap53 h.q.hp (by decide) (0) with g1|g1
       ·exfalso;linarith only[vr,w1,g1]
       ·linarith only[g1,ie,w8,j0,m6,m7,t9,uv,y0,j6,cm,j3,wax0,hk,w1,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q5|q5
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·linarith only[hk,w8,m7,h.q.ha,q5,un,m6,w1,cm,t9,av,bone,y2,re,y,lmu3,q1,y3,q0,bzero,j0]
     ·linarith only[cm,hk,q1,h.q.hv.1,q5,m7,m6,un,w1,w8,bone,y,t9,re,lmu3,y2,av,y3,q0,bzero,j0]
    ·rcases nu with q1|q1
     ·linarith only[cm,hk,q0,rv,q5,m7,m6,un,w1,w8,bone,y2,t9,lmu3,re,y,av,y3,q1,bzero,j0]
     ·linarith only[cm,hk,ue,q0,q5,m7,m6,uv,w1,w8,bone,y2,t9,rv,y,q1,av,y3,lmu3,bzero,j0]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·linarith only[cm,hk,h.q.hv.1,q0,m7,m6,un,w1,w8,bone,re,t9,lmu2,y,y2,q1,av,y3,bzero,j0]
     ·linarith only[cm,hk,h.q.hv.1,q0,m7,m6,un,w1,w8,bone,y,t9,re,lmu2,y2,av,y3,q1,bzero,j0]
    ·rcases nu with q1|q1
     ·linarith only[cm,hk,rv,q1,m7,m6,un,w1,w8,bone,y2,t9,lmu,re,y,av,y3,q0,bzero,j0]
     ·rcases nearDiv53 nuq3 with q8|⟨q8,j2⟩
      ·linarith only[m7,hk,w4,w8,q5,w1,m6,cm,t9,uv,bone,y2,q8,y,lmu3,q1,y3,q0,bzero,j0]
      ·rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
       ·exfalso;linarith only[q6,j0]
       ·rcases h.vCases with q7|⟨q7,f4,g6,g8,y0,y6⟩
        ·rcases h.uCases with j1|⟨j1,f8,o4,o6,o5⟩
         ·rcases nearDiv53 nuq2 with f2|⟨f2,g0⟩
          ·linarith only[m7,q8,w4,q7,hk,m6,w1,t9,j1,bone,f1,y2,f2,y,q1,y3,q0,bzero,j0]
          ·rcases nearDiv53 nuq with y4|⟨y4,o2⟩
           ·linarith only[m7,q8,w4,q7,g0,hk,m6,w1,t9,j1,bone,f1,y4,y,q1,y3,y2,bzero,j0]
           ·rcases splitGap53 h.modT (by decide) (0) with g1|g1
            ·rcases step53 k (0) with g9|g9
             ·linarith only[hk,q8,re,q7,g9,g0,h.q.hs,m7,j1,t9,g1,f1,y2,y,m6,y3,o2,bzero,j0]
             ·linarith only[hk,q8,j1,q7,g0,g9,w8,t9,w1,g1,f1,y2,y,ue,y3,o2,bzero,j0]
            ·rcases step53 k (0) with g9|g9
             ·linarith only[q8,re,m6,h.q.he.1,g0,g1,hk,m7,g9,t9,bone,uk,f1,y2,y,ie,y3,o2,j0]
             ·linarith only[hk,q8,re,bone,q7,g0,g1,w8,t9,g9,ue,f1,y2,y,w1,y3,o2,j0]
         ·rcases nearDiv53 nuq2 with f2|⟨f2,g0⟩
          ·linarith only[m7,q8,w4,bone,hk,m6,uv,w1,t9,f1,y2,f2,y,q1,j1,y3,q0,bzero,j0]
          ·rcases nearDiv53 nuq with y4|⟨y4,o2⟩
           ·linarith only[m7,q8,w4,bone,g0,hk,m6,uv,w1,t9,f1,y4,y,q1,j1,y3,y2,bzero,j0]
           ·rcases h.fix with g1|⟨g1,t4,t5⟩
            ·exfalso;linarith only[f8,g1]
            ·rcases h.cash67 with g9|⟨g9,t0⟩
             ·exfalso;linarith only[f8,g9]
             ·rcases splitGap53 h.q.hp (by decide) (0) with o0|o0
              ·linarith only[bone,q8,w1,o5,hk,g0,o4,uv,t0,ut,ur,o0,f1,y2,y,j1,y3,o2,j0]
              ·linarith only[w8,q8,o0,w1,bone,g0,m7,m6,uv,t9,hk,f1,y2,y,j1,y3,o2,bzero,j0]
        ·have vr:=hv q7
         rcases nearDiv53 nuq2 with j1|⟨j1,f8⟩
         ·linarith only[m7,q8,w4,hk,m6,w8,w1,t9,uv,y0,f1,y2,j1,y,q1,y3,q0,bzero,j0]
         ·rcases nearDiv53 nuq with f2|⟨f2,g0⟩
          ·linarith only[m7,q8,w4,f8,hk,m6,w8,w1,t9,uv,y0,f1,f2,y,q1,y3,y2,bzero,j0]
          ·rcases splitGap53 h.q.hp (by decide) (0) with y4|y4
           ·exfalso;linarith only[vr,w1,y4]
           ·linarith only[q8,y4,ie,w8,f8,hk,m6,m7,t9,uv,y0,f1,y2,y,w1,y3,g0,bzero,j0]
       ·linarith only[m7,q8,w8,f1,m6,w1,t9,uv,bone,hk,y2,rv,y,q1,ue,y3,q0,bzero,q6]
       ·linarith only[m7,q8,w8,f1,m6,w1,t9,uv,bone,hk,y2,rv,y,q1,ue,y3,q0,bzero,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.floor;have t9:=h.pay.pos;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5⟩
  ·have oneAll:=mainBands73 (by decide) (one j0) (mainY j0) (mainJ j0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m6,w4,w3,m7,m0,wax0,hg]
   ·exfalso;linarith only[w3,m0,w4,wax0,m6,hw,m7,high.eq,hg]
   ·obtain ⟨q5,q4,j3⟩:=mixCell
    obtain ⟨q0,q9,j6⟩:=jetCell
    linarith only[m7,bone,av,la,w1,w6,m6,w4,hg,high.eq,t9,wax1,wax2,j3,j6,bzero,wax0]
   ·obtain ⟨q5,q4⟩:=mixCell
    obtain ⟨q0,q9⟩:=jetCell
    rcases h.vCases with q1|⟨q1,j4,f0,j7,g7,o7⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases h.uCases with q6|⟨q6,f1,f9,g3,y1⟩
      ·rcases splitGap53 h.q.hp (by decide) (229) with q7|q7
       ·exfalso;linarith only[q7,high.eq,w1,w3,m0,m7,m6,hg,w4,wax0]
       ·linarith only[t9,la,high.eq,q7,q6,wax0,w6,m6,q1,w1,hg,av,q8,w7,wax1,q4,q9,bzero]
      ·rcases step53 r (462) with q7|q7
       ·linarith only[w1,high.eq,m7,f9,w4,w6,q7,t9,hg,m6,um,q8,w7,wax1,q4,q9,bzero,wax0]
       ·linarith only[q7,w8,w3,wax0,j0,m6,uv,m7,cm,q8,w7,wax1,q4,t9,q9,bzero,w1]
     ·rcases splitGap53 h.q.hp (by decide) (229) with q6|q6
      ·exfalso;linarith only[high.eq,w1,m0,m7,m6,hg,w4,q6,w3,wax0]
      ·linarith only[q8,la,high.eq,q6,m0,wax0,w6,m6,q1,w1,hg,av,t9,w7,wax1,q4,q9,bone]
    ·rcases splitGap53 h.q.hp (by decide) (230) with q8|q8
     ·exfalso;linarith only[high.eq,q8,j4,j7,w1,hg,wax0]
     ·linarith only[q1,high.eq,w8,ie,wax0,j0,q8,t9,uv,g7,w7,wax1,q4,j4,q9,bzero,cm]
   ·obtain ⟨q5,q4,j3,f3⟩:=mixCell
    obtain ⟨q0,q9,j6,j9⟩:=jetCell
    rcases h.vCases with q1|⟨q1,j4,f0,j7,g7,o7⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases h.uCases with q6|⟨q6,f1,f9,g3,y1⟩
      ·linarith only[m6,high.eq,la,q6,w4,w6,w1,t9,hg,av,q8,wax1,wax3,f3,j9,bzero,wax0]
      ·rcases step53 r (411) with q7|q7
       ·linarith only[w1,high.eq,uv,m7,f9,q7,w6,t9,hg,um,q8,wax1,wax3,f3,m6,j9,bzero,wax0]
       ·linarith only[q7,t9,um,m7,j0,m6,q1,w8,cm,q8,wax1,wax3,f3,w1,j9,bzero,wax0]
     ·linarith only[m6,high.eq,la,m0,w4,w6,q8,t9,hg,q1,av,bone,wax1,wax3,f3,j9,w1,wax0]
    ·linarith only[ut,high.eq,m7,j4,w8,w6,t9,m6,hg,w1,uv,g7,wax1,wax3,f3,j9,bzero,wax0]
   ·obtain ⟨q5,q4,j3⟩:=mixCell
    obtain ⟨q0,q9,j6⟩:=jetCell
    rcases h.vCases with q1|⟨q1,j4,f0,j7,g7,o7⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases h.uCases with q6|⟨q6,f1,f9,g3,y1⟩
      ·rcases splitGap53 h.q.hp (by decide) (178) with q7|q7
       ·exfalso;linarith only[w4,w3,m7,w1,m0,high.eq,m6,hg,q7,wax0]
       ·linarith only[cm,high.eq,q7,la,q6,q1,j0,w8,m6,t9,w1,q8,w7,wax2,j3,j6,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q7|q7
       ·exfalso;linarith only[w3,m7,w4,f9,high.eq,q7,hg,w1,m6,wax0]
       ·linarith only[t9,q7,w1,m6,j0,m7,q8,w8,um,q1,w7,wax2,j3,cm,j6,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·exfalso;linarith only[w4,m7,w1,m0,high.eq,m6,hg,q6,w3,wax0]
      ·linarith only[cm,high.eq,q6,bone,w1,q1,j0,w8,m6,q8,av,t9,w7,wax2,j3,j6,la,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (179) with q8|q8
     ·exfalso;linarith only[j4,high.eq,j7,w1,hg,q8,wax0]
     ·linarith only[ie,t8,cm,j0,q8,w8,uv,av,high.eq,g7,w7,wax2,j3,j4,j6,bzero,wax0]
   ·obtain ⟨q5,q4,j3,_⟩:=mixCell
    obtain ⟨q0,q9,j6,_⟩:=jetCell
    rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7,g7⟩|⟨q1,j4,f0,j7,g7⟩
    ·linarith only[j4,av,w4,high.w2,lm,j0,w1,cm,high.eq,bone,un,wax1,wax2,j3,j6,t8,wax0]
    ·rcases step53 p (1653) with q8|q8
     ·linarith only[j7,f0,w1,w3,high.eq,j0,cm,ie,q1,ut,wax1,wax2,j3,q8,j6,bzero,wax0]
     ·rcases h.vCases with q6|⟨q6,f1,f9,g3,y1,y9⟩
      ·rcases step53 i (0) with q7|q7
       ·linarith only[j7,f0,q7,cm,q6,m0,j0,lm,high.eq,q1,ut,wax1,wax2,j3,j6,bzero,wax0]
       ·linarith only[lm,av,q7,q6,high.eq,j0,cm,q8,w1,q1,un,wax1,wax2,j3,j6,bzero,wax0]
      ·linarith only[j7,q6,cm,high.eq,high.w2,w4,j0,w1,uv,q1,wax1,wax2,j3,f1,j6,bzero,wax0]
    ·rcases h.vCases with q8|⟨q8,j2,j8,j5,g5,y8⟩
     ·linarith only[j7,cm,m0,lm,j0,w1,j4,q8,q1,ut,wax1,wax2,j3,high.eq,j6,bzero,wax0]
     ·exfalso;linarith only[w8,f0,high.w2,w1,q8,j2]
    ·linarith only[j7,w3,w1,high.eq,lm,j0,j4,cm,q1,ut,wax1,wax2,j3,ie,j6,bzero,wax0]
    ·linarith only[j7,w1,cm,j4,high.eq,j0,w3,lm,q1,ut,wax1,wax2,j3,ie,j6,bzero,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q5,q4⟩:=mixCell
     obtain ⟨q0,q9⟩:=jetCell
     rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7,g7⟩|⟨q1,j4,f0,j7,g7⟩
     ·linarith only[j4,av,w4,high.w2,w1,j0,lm,cm,high.eq,bone,un,w7,y7,q4,q9,t8,wax0]
     ·linarith only[j7,high.eq,w1,w3,f0,j0,cm,ie,q1,ut,w7,y7,q4,high.w2,q9,bzero,wax0]
     ·linarith only[j7,w4,cm,high.w5,high.w2,j0,w1,w8,q1,ut,w7,y7,q4,high.eq,q9,bzero,wax0]
     ·linarith only[j7,w3,w1,high.eq,lm,j0,j4,cm,q1,ut,w7,y7,q4,ie,q9,bzero,wax0]
     ·linarith only[j7,w3,cm,j4,w1,j0,high.eq,lm,q1,ut,w7,y7,q4,ie,q9,bzero,wax0]
    ·obtain ⟨q5,q4⟩:=mixCell
     obtain ⟨q0,q9⟩:=jetCell
     rcases h.mains60 high with ⟨q1,j4⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7⟩|⟨q1,j4,f0,j7,g7⟩|⟨q1,j4,f0,j7,g7⟩
     ·linarith only[j4,av,w4,high.w2,w1,j0,cm,high.eq,lm,bone,un,w7,wax1,q4,q9,t8,ge8]
     ·linarith only[j7,high.eq,high.w2,j4,w1,f0,j0,cm,w3,av,q1,w7,wax1,q4,q9,bzero,ge8]
     ·linarith only[j7,w1,cm,high.w5,w4,j0,high.w2,w8,q1,ut,w7,wax1,q4,high.eq,q9,bzero,ge8]
     ·linarith only[j7,lm,w1,high.eq,j4,j0,w3,cm,q1,ut,w7,wax1,q4,ie,q9,bzero,ge8]
     ·linarith only[j7,w3,cm,j4,w1,j0,high.eq,lm,q1,ut,w7,wax1,q4,ie,q9,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q5|⟨q5,q4⟩|q5
   ·linarith only[un,high.eq,la,f5,q5,m6,w1,m7,t9,av,bone,w7,y,y2,y3,bzero,j0]
   ·linarith only[m7,av,f5,high.eq,la,m6,t9,j0,w1,bone,un,q4,y,y2,y3,bzero,q5]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9⟩|⟨q0,q9,j6,j9,f6⟩|⟨q0,q9,j6,j9,f6⟩
    ·linarith only[q9,f5,w4,high.w2,lm,av,w1,j0,high.eq,bone,un,w7,y,y2,y3,t8,q5]
    ·linarith only[j9,j6,f5,w3,high.eq,w1,j0,ie,q0,ut,w7,y,y2,high.w2,y3,bzero,q5]
    ·linarith only[j9,f5,j0,high.w5,high.w2,w4,w1,w8,q0,ut,w7,y,y2,high.eq,y3,bzero,q5]
    ·linarith only[j9,w3,w1,high.eq,lm,q9,f5,j0,q0,ut,w7,y,y2,ie,y3,bzero,q5]
    ·linarith only[j9,f5,j0,q9,high.eq,w1,w3,lm,q0,ut,w7,y,y2,ie,y3,bzero,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q5|⟨q5,q4,j3⟩|q5
   ·linarith only[un,f5,la,q5,high.eq,m6,w1,m7,t9,av,bone,w7,y,y2,y3,bzero,j0]
   ·linarith only[t9,f5,av,la,high.eq,high.w2,m6,w1,j0,bone,m7,q4,y,y2,y3,bzero,q5]
   ·linarith only[q5,j0,w3,lm,w1,bone,t8,av,cm,high.w2,high.eq,w4,w7,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f5,lm,m6,w1,m7,t9,w8,bone,w7,y,y2,y3,bzero,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
