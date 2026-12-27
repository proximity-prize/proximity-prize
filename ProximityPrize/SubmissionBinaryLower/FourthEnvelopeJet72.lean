import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem F301e0r6144g6:RulesB72 .f 128 ⟨654046688740339963139328,589426697161857858054272,-695068359065351941552640,135225626259897131988576,429116882873018994219424,-564342509132916126208000,-44313997356546019716640,0,94064847681990928187047,695068359065351941552640,13270646898172600217600,-65899093660357981919808,-293107202599833531369374,0,23269958572840065094904,11283292740475232350786,5539249669568252464580⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pos;have y3:=h.q.he.1;have y4:=h.q.he.2;have y5:=h.q.hv.1;have y6:=h.q.hv.2;have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o1:=h.q.hr;have o3:=h.q.hX;have o5:=h.limit;have o7:=h.bi;have o8:=h.b0;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
   ·linarith only[t0,ue,o0,erz,y8,o7,ezr,y2,h.pay.pole.1,q4,l0,x0,y0,bzero]
   ·linarith only[t0,re,erz,ezr,y8,o7,o0,y2,bone,un,l0,x0,y0,q4]
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith only[hz.hw,y3,az,q4,o8,y5,y6,o9,t0]
   ·linarith only[q9,hz.hw,ez,az,o1,y8,o7,erz,y6,bone,ezr,y9,o3,y0,q4,t0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,q5⟩|⟨q1,q6,j2,q5⟩|⟨q1,q6,j2,q5⟩|⟨q1,q6,j2,q5⟩|⟨q1,q6,j2,q5⟩
    ·linarith only[q6,hz.hw,ez,az,o1,y8,o7,un,y6,bone,y9,o3,y0,ezr,q1,t0]
    ·linarith only[q4,o5,ez,ezr,q1,y8,o7,q6,un,re,y9,o3,y0,o0,bzero,t0]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·linarith only[q5,ezr,y5,erz,y8,o7,hz.hw,o1,q1,y6,y9,o3,y0,q2,bzero,t0]
     ·linarith only[q2,erz,o5,y8,o7,hz.hw,y6,y3,q1,ut,y9,o3,y0,o1,bzero,t0]
     ·linarith only[q2,y5,erz,y8,o7,ezr,o5,j0,q1,o1,y9,o3,y0,y3,bzero,t0]
     ·linarith only[q2,y6,y5,ezr,q1,y8,o7,erz,y3,j2,ut,y9,o3,y0,bzero,t0]
     ·linarith only[q2,q1,o1,y8,o7,y3,erz,y5,ezr,y6,y9,o3,y0,o5,bzero,t0]
     ·linarith only[q2,q1,o5,erz,y6,y8,o7,y3,y5,o1,y9,o3,y0,ezr,bzero,t0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·linarith only[q1,q3]
       ·linarith only[q6,q3]
       ·linarith only[q5,o1,y3,erz,y8,o7,ezr,q0,q1,y5,y9,o3,y0,q3,bzero,t0]
       ·linarith only[q3,erz,ez,o1,y3,y8,o7,y5,q1,ut,y9,o3,y0,o5,bzero,t0]
       ·linarith only[q3,y5,j3,y3,y8,o7,ezr,o5,q1,o1,y9,o3,y0,erz,bzero,t0]
       ·linarith only[q3,y5,q5,ezr,y8,o7,y3,erz,q1,un,y9,o3,y0,y6,bzero,t0]
       ·linarith only[q3,q1,re,o5,y8,o7,erz,ezr,y3,y6,y9,o3,y0,y5,bzero,t0]
       ·linarith only[q3,q1,y3,o5,erz,y8,o7,y5,y6,o1,y9,o3,y0,ezr,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q5,q8,y3,o1,y8,o7,ezr,erz,q1,y5,y9,o3,y0,q3,bzero,t0]
       ·linarith only[q3,y6,ut,o1,o5,y8,o7,q1,erz,y3,y9,o3,y0,y5,bzero,t0]
       ·linarith only[o5,j3,ut,o1,y8,o7,y3,erz,ezr,q1,y9,o3,y0,ez,bzero,t0]
       ·linarith only[q3,y5,q5,y8,o7,q1,y6,erz,ezr,ut,y9,o3,y0,o1,bzero,t0]
       ·linarith only[q3,y6,o1,erz,y8,o7,ezr,o5,re,q1,ut,y9,o3,y0,bzero,t0]
       ·linarith only[q3,y3,o5,erz,y8,o7,ut,y6,y5,q1,y9,o3,y0,o1,bzero,t0]
      ·linarith only[q5,q0,y5,y8,o7,q1,y6,erz,ezr,ut,y9,o3,y0,o1,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q0,o1,y3,erz,y8,o7,ezr,q5,q1,y5,y9,o3,y0,q3,bzero,t0]
       ·linarith only[y6,y3,q1,o5,erz,y8,o7,q3,o1,y5,y9,o3,y0,ut,bzero,t0]
       ·linarith only[erz,y3,ut,ez,y8,o7,o5,j3,ezr,q1,y9,o3,y0,o1,bzero,t0]
       ·linarith only[ezr,y5,q5,y8,o7,erz,q3,y3,q1,o1,y9,o3,y0,y6,bzero,t0]
       ·linarith only[q3,erz,y6,y8,o7,ezr,o5,re,q1,ut,y9,o3,y0,o1,bzero,t0]
       ·linarith only[q3,y3,o5,erz,y8,o7,ut,y6,y5,q1,y9,o3,y0,o1,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q0,o1,q5,y3,y8,o7,ezr,erz,q1,y5,y9,o3,y0,q3,bzero,t0]
       ·linarith only[o1,q1,y3,o5,erz,y8,o7,q3,y6,ut,y9,o3,y0,y5,bzero,t0]
       ·linarith only[y5,erz,ez,y8,o7,un,y3,ezr,j3,q1,y9,o3,y0,o5,bzero,t0]
       ·linarith only[erz,q3,q5,ezr,re,y8,o7,o1,q1,ut,y9,o3,y0,y6,bzero,t0]
       ·linarith only[y5,erz,ezr,y3,y8,o7,un,y6,q3,q1,y9,o3,y0,o5,bzero,t0]
       ·linarith only[q3,y3,o5,erz,y8,o7,ut,y6,y5,q1,y9,o3,y0,o1,bzero,t0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,erz,y3,y5,o1,y8,o7,q2,q0,q1,ut,y9,o3,y0,bzero,t0]
      ·linarith only[q5,q8,q2,y5,o1,y8,o7,y3,ezr,q1,y9,o3,y0,erz,bzero,t0]
      ·linarith only[q5,q0,q2,o1,y8,o7,q1,y5,ezr,y3,y9,o3,y0,erz,bzero,t0]
      ·linarith only[q0,q2,ezr,y5,y8,o7,q5,y3,q1,re,y9,o3,y0,erz,bzero,t0]
      ·linarith only[q0,q2,o0,y3,j2,y8,o7,ut,ezr,q1,y9,o3,y0,erz,bzero,t0]
    ·linarith only[q5,q1,ez,o1,j2,y8,o7,erz,y5,re,ut,y9,o3,y0,bzero,t0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q0,q6]
      ·linarith only[q5,q1,ezr,y3,y8,o7,hz.hw,q2,o1,erz,y9,o3,y0,q0,bzero,t0]
      ·linarith only[o5,q0,ez,erz,y5,y8,o7,o1,q1,ut,y9,o3,y0,y3,bzero,t0]
      ·linarith only[ezr,q8,o1,y5,y8,o7,y3,erz,q1,o5,y9,o3,y0,y6,bzero,t0]
      ·linarith only[q5,q0,y3,re,erz,y8,o7,y5,ezr,q1,y9,o3,y0,y6,bzero,t0]
      ·linarith only[q0,y3,o1,o5,ez,y8,o7,erz,ezr,q1,y9,o3,y0,y5,bzero,t0]
      ·linarith only[q0,q1,erz,o5,ez,y8,o7,y3,ezr,re,y9,o3,y0,y5,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[j0,erz,q2,y3,y8,o7,o1,ezr,q1,y5,y9,o3,y0,q0,bzero,t0]
      ·linarith only[y6,o5,erz,o1,y3,y8,o7,ut,q0,q1,y5,y9,o3,y0,bzero,t0]
      ·linarith only[q8,erz,o1,y3,y8,o7,o5,ezr,q1,y5,y9,o3,y0,y6,bzero,t0]
      ·linarith only[q5,q0,y3,o1,y8,o7,erz,y6,q1,ut,y9,o3,y0,hz.hw,bzero,t0]
      ·linarith only[q1,o5,y5,erz,y3,y8,o7,y6,q0,ezr,un,y9,o3,y0,bzero,t0]
      ·linarith only[q0,o1,erz,y5,y8,o7,o5,y6,q1,ut,y9,o3,y0,hz.hw,bzero,t0]
     ·linarith only[q5,q2,y3,hz.hw,y8,o7,erz,o1,q1,ut,y9,o3,y0,y6,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,o1,y3,erz,y8,o7,ezr,q5,q1,y5,y9,o3,y0,q0,bzero,t0]
      ·linarith only[o1,y6,y3,o5,erz,y8,o7,q0,y5,q1,y9,o3,y0,ut,bzero,t0]
      ·linarith only[ezr,o1,erz,q8,y3,y8,o7,o5,q1,y5,y9,o3,y0,y6,bzero,t0]
      ·linarith only[o1,erz,q0,y6,y8,o7,hz.hw,q5,q1,ut,y9,o3,y0,y3,bzero,t0]
      ·linarith only[q0,y6,re,o1,y8,o7,erz,o5,q1,ut,y9,o3,y0,ezr,bzero,t0]
      ·linarith only[q0,y6,hz.hw,erz,y8,o7,o5,o1,q1,ut,y9,o3,y0,y5,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,o1,y3,erz,y8,o7,ezr,q5,q1,y5,y9,o3,y0,q0,bzero,t0]
      ·linarith only[o1,q1,y5,o5,y3,y8,o7,q0,y6,ut,y9,o3,y0,erz,bzero,t0]
      ·linarith only[y3,re,ez,erz,y8,o7,ezr,q8,q1,ut,y9,o3,y0,o5,bzero,t0]
      ·linarith only[ezr,y5,y3,y6,y8,o7,q0,q5,o1,q1,y9,o3,y0,erz,bzero,t0]
      ·linarith only[erz,ezr,y6,q0,y8,o7,y5,o5,un,q1,y9,o3,y0,y3,bzero,t0]
      ·linarith only[q0,y6,hz.hw,erz,y8,o7,o5,o1,q1,ut,y9,o3,y0,y5,bzero,t0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q0,q6]
      ·linarith only[q5,q1,ezr,y3,y8,o7,hz.hw,q2,o1,erz,y9,o3,y0,q0,bzero,t0]
      ·linarith only[o5,q0,ez,erz,y5,y8,o7,o1,q1,ut,y9,o3,y0,y3,bzero,t0]
      ·linarith only[y6,q8,o1,y8,o7,y5,erz,ezr,q1,o5,y9,o3,y0,y3,bzero,t0]
      ·linarith only[q5,q0,erz,q1,y5,y8,o7,y3,ez,re,y9,o3,y0,ezr,bzero,t0]
      ·linarith only[q0,y3,o5,ez,y8,o7,o1,erz,ezr,q1,y9,o3,y0,y5,bzero,t0]
      ·linarith only[q0,q1,ez,o5,y5,y8,o7,y3,ezr,re,y9,o3,y0,erz,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,j0,o1,y3,y8,o7,ezr,erz,q1,y5,y9,o3,y0,q0,bzero,t0]
      ·linarith only[o5,y6,o1,ut,y8,o7,y3,q0,q1,erz,y9,o3,y0,hz.hw,bzero,t0]
      ·linarith only[q8,y3,o1,o5,y8,o7,ezr,erz,q1,y5,y9,o3,y0,y6,bzero,t0]
      ·linarith only[q5,q0,y5,o1,y8,o7,erz,y6,q1,ut,y9,o3,y0,hz.hw,bzero,t0]
      ·linarith only[q1,erz,y6,o1,y8,o7,re,o5,q0,ezr,ut,y9,o3,y0,bzero,t0]
      ·linarith only[q0,y6,o1,y5,y8,o7,erz,o5,q1,ut,y9,o3,y0,hz.hw,bzero,t0]
     ·linarith only[q5,q2,y5,hz.hw,y8,o7,erz,o1,q1,ut,y9,o3,y0,y6,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,erz,y3,o1,y8,o7,ezr,q5,q1,y5,y9,o3,y0,q0,bzero,t0]
      ·linarith only[o1,y6,o5,y3,y8,o7,erz,q0,y5,q1,y9,o3,y0,ut,bzero,t0]
      ·linarith only[erz,q8,y3,o1,o5,y8,o7,ezr,q1,y5,y9,o3,y0,y6,bzero,t0]
      ·linarith only[y5,q0,o1,erz,y8,o7,hz.hw,q5,q1,ut,y9,o3,y0,y6,bzero,t0]
      ·linarith only[q0,o1,ezr,re,y8,o7,erz,o5,q1,ut,y9,o3,y0,y6,bzero,t0]
      ·linarith only[q0,o1,hz.hw,y6,y8,o7,erz,o5,q1,ut,y9,o3,y0,y5,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q0,q6]
      ·linarith only[q2,erz,y3,o1,y8,o7,ezr,q5,q1,y5,y9,o3,y0,q0,bzero,t0]
      ·linarith only[o1,q1,y3,o5,y8,o7,erz,q0,y5,ut,y9,o3,y0,y6,bzero,t0]
      ·linarith only[y3,ezr,re,ez,y8,o7,ut,erz,q8,q1,y9,o3,y0,o5,bzero,t0]
      ·linarith only[o1,erz,hz.hw,y5,y8,o7,q0,q5,q1,ut,y9,o3,y0,y6,bzero,t0]
      ·linarith only[y5,y6,q0,y3,y8,o7,erz,o5,q1,un,y9,o3,y0,ezr,bzero,t0]
      ·linarith only[q0,o1,y6,hz.hw,y8,o7,erz,o5,q1,ut,y9,o3,y0,y5,bzero,t0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q4|⟨q4,q9,j6⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[kwz,q1,y5,ez,tf]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[y4,ez,kwz,y8,o7,o0,kz,y2,ut,y9,o3,y0,q4,bzero,q2]
     ·rcases h.neg hz with q0|⟨q0,q8⟩
      ·rcases h.vCases with q3|⟨q3,j3,f5,f6,f7,f8⟩
       ·rcases h.zeros60 with ⟨j7,j1⟩|⟨j7,j1⟩|⟨j7,j1,j4,j8⟩|⟨j7,j1,j4,j8⟩|⟨j7,j1,j4,j8⟩|⟨j7,j1,j4,j8⟩|⟨j7,j1,j4,j8⟩
        ·linarith only[j7,q4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f3|f3
         ·rcases step53 r (32) with j9|j9
          ·linarith only[q4,j9,q1,q3,y8,o7,kwz,o0,y2,h.q.hK,ut,y9,o3,y0,bzero]
          ·linarith only[q3,y4,j9,ay,y8,o7,j1,o0,y2,q4,ut,y9,o3,y0,f3,bzero,q2]
         ·rcases step53 k (0) with j9|j9
          ·linarith only[o9,j9,y5,y8,o8,q1,y3,y2,q4,ut,y9,o3,y0,bzero,q2]
          ·linarith only[q3,ez,q1,o0,y8,o7,j9,y2,q4,ut,y9,o3,y0,bzero,q2]
        ·linarith only[ez,o0,o9,j1,y8,o8,j4,h.pay.floor,y4,q4,ut,y9,o3,y0,bzero,tf]
        ·linarith only[j8,ez,o9,j1,y8,o8,j4,y4,q4,ut,y9,o3,y0,o0,bzero,tf]
        ·linarith only[ez,o0,o9,j1,y8,o8,j4,h.pay.floor,y4,q4,ut,y9,o3,y0,bzero,tf]
        ·linarith only[o0,q3,o9,j1,y8,o8,j8,j4,q4,ut,y9,o3,y0,y4,bzero,tf]
        ·linarith only[y4,ez,o9,j1,y8,o8,j8,j4,q4,ut,y9,o3,y0,o0,bzero,tf]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
        linarith only[q0,q3,ut,o0,y8,o8,o9,y2,ez,y9,o3,y0,q4,bzero,tf]
      ·rcases h.vCases with q3|⟨q3,j3,f5,f6,f7,f8⟩
       ·linarith only[q0,q1,y8,o7,o0,ut,y2,q4,q3,y9,o3,y0,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
        linarith only[ut,q3,o0,y8,o7,kz,q8,y2,q4,ez,y9,o3,y0,bzero,tf]
   ·rcases h.uCases with q1|⟨q1,q6,j2,q5,f4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[kwz,y5,q2,ez,tf]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[q4,q1,q0]
      ·linarith only[q0,un,h.q.hK,q2,q9,y8,o7,kwz,o0,y2,bone,y9,o3,y0,y4]
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q4,q2]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[kwz,y5,ez,q0,tf]
      ·linarith only[y4,j0,q0,o0,y8,o7,f4,bone,av,q9,y9,o3,y0,um,bzero,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pos;have y3:=h.q.he.1;have y9:=h.q.hL;have o0:=h.q.hi;have o3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,f0⟩|⟨f1,f0⟩
  ·rcases hf with q4|q4
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,h.so,q4,o0,av,h.q.hc,h.b0,ie,h.q.ha,y2,bone,y9,o3,f0,y3,bzero,hg]
    ·linarith only[h.so,q1,ie,o0,h.q.hc,h.bi,f1,y2,uv,bone,y9,o3,f0,y3,bzero,hg]
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,y3,h.so,h.q.hv.1,av,h.q.hc,h.b0,o0,f1,y2,bone,un,y9,o3,f0,bzero,hg]
    ·linarith only[h.so,q1,ie,o0,h.q.hc,h.bi,f1,y2,uv,bone,y9,o3,f0,y3,bzero,hg]
  ·linarith only[h.so,f1,o0,her,gr,h.bi,ie,y2,uv,bone,y9,o3,f0,y3,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pos;have y3:=h.q.he.1;have y5:=h.q.hv.1;have y8:=h.q.hc;have o0:=h.q.hi;have o7:=h.bi;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q4|q4
    ·linarith only[hk,y3,o9,h.q.ha,q4,y8,h.b0,y5,o0,y2,av,bone,wax0,hX,wax1,lmu,bzero,hg]
    ·linarith only[o9,hk,o0,q4,y8,o7,ie,y2,uv,bone,wax0,hX,wax1,lmu,y3,bzero,hg]
   ·rcases nu with q4|q4
    ·linarith only[hk,y3,o9,h.q.ha,q4,y8,h.b0,y5,o0,y2,av,bone,hg,wax0,wax3,xmu,bzero,wax1]
    ·linarith only[o9,hk,o0,q4,y8,o7,ie,y2,uv,bone,hg,wax0,wax3,xmu,y3,bzero,wax1]
   ·rcases nu with q4|q4
    ·linarith only[hk,y3,o9,h.q.ha,wax0,y8,h.b0,y5,o0,y2,av,bone,hg,q4,xmu,lmu,bzero,wax3]
    ·linarith only[o9,hk,o0,wax0,y8,o7,ie,y2,uv,bone,hg,q4,xmu,lmu,y3,bzero,wax3]
   ·rcases nu with q4|q4
    ·linarith only[hk,re,o9,ie,q4,y8,h.b0,un,o0,y2,av,bone,h.q.hr,cm,xmu,lmu,bzero,wax2]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[o9,hk,o0,q7,o7,y3,ie,y2,ur,q1,wax1,cm,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,h.q.hs,y3,q1,o0,q7,o7,y5,y2,bone,un,wax1,cm,wax0,rv,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q4|q4
   ·linarith only[hk,y3,o9,h.q.ha,q4,o0,h.b0,y5,cm,y2,av,bone,y,xmu,h.q.hr,lmu,bzero,q7]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[o9,hk,o0,q4,ie,o7,cm,y2,uv,bone,y,q1,xmu,lmu,y3,bzero,q7]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith only[q2,q7]
     ·linarith only[ur,q1,re,h.q.hK,ie,ue,o7,o9,o0,y2,bone,q6,j0,xmu,y,bzero,q7]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[ur,q1,uk,h.q.hK,ie,ue,xmu,o7,o9,o0,y2,q0,q6,j0,y,bzero,q2]
      ·linarith only[q1,re,o7,ie,q4,xmu,y3,o9,o0,y2,bone,un,hk,q0,j0,y,q2]
     ·linarith only[ur,q1,re,h.q.hK,ie,j0,ue,o7,o9,o0,y2,bone,q6,xmu,y,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pos;have y3:=h.q.he.1;have y4:=h.q.he.2;have y5:=h.q.hv.1;have y6:=h.q.hv.2;have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o2:=h.q.ha;have o3:=h.q.hX;have o7:=h.bi;have o8:=h.b0;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f2⟩|⟨q7,f2⟩|⟨q7,f2⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,o8,y6,y5,o9,o2,wax0,hg]
   ·linarith only[y5,o2,y6,wax0,o8,hw,o9,high.eq,hg]
   ·linarith only[hw,y5,bone,av,ie,o9,y8,o8,o2,hg,high.eq,y2,wax1,o3,wax2,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[y5,high.eq,o9,y3,o0,y8,o8,av,hg,y2,q4,un,y9,o3,wax1,bzero,wax0]
    ·linarith only[q4,high.eq,bone,o9,y3,o0,y8,o8,un,hg,y2,y5,y9,o3,wax1,av,wax0]
   ·linarith only[o8,high.eq,o9,y3,o0,y8,y5,y2,hg,av,bone,un,wax1,wax2,wax3,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·rcases step53 r (89) with q1|q1
     ·linarith only[y5,o9,q1,o2,high.eq,y8,o8,y2,hg,ie,av,q4,y9,wax1,wax2,bzero,wax0]
     ·rcases h.uCases with q2|⟨q2,j0,f9,g1,g2⟩
      ·rcases h.vCases with q0|⟨q0,q8,g3,g4,g5,g6⟩
       ·rcases step53 k (83) with q3|q3
        ·linarith only[ie,y2,y5,q3,q7,o8,cm,q1,o9,q2,q4,y9,wax1,wax2,bzero,wax0]
        ·linarith only[y3,o0,q1,q2,q7,o7,q0,cm,y2,q3,q4,y9,wax1,wax2,bzero,wax0]
       ·linarith only[ie,high.eq,o0,o9,q8,y2,y8,q0,o8,hg,q2,q4,y9,wax1,wax2,bzero,wax0]
      ·rcases step53 r (91) with q0|q0
       ·linarith only[high.eq,o9,f9,y5,y8,q0,ie,hg,o8,um,q4,y9,wax1,wax2,y2,bzero,wax0]
       ·linarith only[q0,y5,o9,uv,q7,cm,o0,y3,o7,q4,y9,wax1,wax2,y2,bzero,wax0]
    ·linarith only[o9,o0,bone,y3,high.eq,y8,o8,y2,hg,q4,un,y5,y9,wax1,wax2,av,wax0]
   ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j5⟩|⟨q4,q9,j6,j5⟩|⟨q4,q9,j6,j5,g0⟩|⟨q4,q9,j6,j5,g0⟩
    ·linarith only[q9,av,y3,high.w2,lm,q7,o7,ie,cm,high.eq,bone,un,wax1,o3,wax2,q4,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
     ·rcases step53 p (373) with q2|q2
      ·linarith only[j5,y5,y6,q9,q2,high.eq,q7,y4,q1,wax0]
      ·linarith only[av,j6,q1,o2,high.eq,y8,o7,hg,q2,y6,q4,y5,wax1,o3,wax2,bzero,wax0]
     ·linarith only[j5,high.eq,o0,j6,ie,q7,o7,q9,cm,q4,ut,wax1,o3,wax2,q1,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q6,j2,q5,f4,g7⟩
     ·linarith only[j5,cm,o2,lm,q7,o7,q9,y4,q1,q4,ut,wax1,o3,wax2,high.eq,bzero,wax0]
     ·linarith only[o0,j6,high.w2,y4,q1,q6]
    ·linarith only[j5,y5,cm,high.eq,lm,q9,q7,o7,y3,q4,ut,wax1,o3,wax2,ie,bzero,wax0]
    ·linarith only[j5,y3,y5,q9,high.eq,q7,o7,cm,lm,q4,ut,wax1,o3,wax2,ie,bzero,wax0]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,y5,lm,high.eq,ie,q7,o7,y4,cm,high.w2,av,bone,y9,o3,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,ie,lm,y5,high.eq,q7,o7,y4,cm,high.w2,av,bone,y9,o3,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y3,f2,high.w2,lm,o8,o0,o9,y2,bone,un,y9,o3,y,bzero,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,f2,y3,high.w2,lm,high.eq,o8,o0,o9,y2,bone,un,y9,o3,y,bzero,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y3,high.w2,f2,lm,o8,o0,o9,y2,bone,un,y9,o3,y,bzero,q7]
