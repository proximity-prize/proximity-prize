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
theorem F238r6144n369:RulesB72 .f 128 ⟨163546626821493293216352,147410199741559487829760,-173818297637381504397728,33726361942139622260920,107401450310528787863880,-141127812252668410124800,-11264609581603868014920,0,23946103462611695651345,221124992985159019014400,3318444931591603330560,-16583274311827816778240,-73180819405299881260320,0,5635731224575832977755,2798536191994014764450,1408076197700483501865⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pos;have y4:=h.q.he.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o2:=h.q.hr;have o4:=h.q.hX;have o6:=h.limit;have o8:=h.bi;have o9:=h.b0;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
   ·linarith only[t0,ue,o1,erz,y9,o8,ezr,y3,h.pay.pole.1,q3,l0,x0,y0,bzero]
   ·linarith only[t0,re,erz,ezr,y9,o8,o1,y3,bone,un,l0,x0,y0,q3]
  ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
   ·linarith only[hz.hw,y4,az,q3,o9,y6,y8,t1,t0]
   ·linarith only[j0,hz.hw,ez,az,o2,y9,o8,erz,y8,bone,ezr,o0,o4,y0,q3,t0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,q5⟩|⟨q1,q6,j2,q5⟩|⟨q1,q6,j2,q5⟩|⟨q1,q6,j2,q5⟩|⟨q1,q6,j2,q5⟩
    ·linarith only[q6,hz.hw,ez,az,o2,y9,o8,un,y8,bone,o0,o4,y0,ezr,q1,t0]
    ·linarith only[q3,o6,ez,ezr,q1,y9,o8,q6,un,re,o0,o4,y0,o1,bzero,t0]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·linarith only[q5,ezr,y6,erz,y9,o8,hz.hw,o2,q1,y8,o0,o4,y0,q2,bzero,t0]
     ·linarith only[q2,erz,o6,y9,o8,hz.hw,y8,y4,q1,ut,o0,o4,y0,o2,bzero,t0]
     ·linarith only[q2,y6,erz,y9,o8,ezr,o6,q9,q1,o2,o0,o4,y0,y4,bzero,t0]
     ·linarith only[q2,y8,y6,ezr,q1,y9,o8,erz,y4,j2,ut,o0,o4,y0,bzero,t0]
     ·linarith only[q2,q1,o2,y9,o8,y4,erz,y6,ezr,y8,o0,o4,y0,o6,bzero,t0]
     ·linarith only[q2,q1,o6,erz,y8,y9,o8,y4,y6,o2,o0,o4,y0,ezr,bzero,t0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j3⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[q5,o2,y4,erz,y9,o8,ezr,q0,q1,y6,o0,o4,y0,q4,bzero,t0]
       ·linarith only[q4,erz,ez,o2,y4,y9,o8,y6,q1,ut,o0,o4,y0,o6,bzero,t0]
       ·linarith only[q4,y6,j3,y4,y9,o8,ezr,o6,q1,o2,o0,o4,y0,erz,bzero,t0]
       ·linarith only[q4,y6,q5,ezr,y9,o8,y4,erz,q1,un,o0,o4,y0,y8,bzero,t0]
       ·linarith only[q4,q1,re,o6,y9,o8,erz,ezr,y4,y8,o0,o4,y0,y6,bzero,t0]
       ·linarith only[q4,q1,y4,o6,erz,y9,o8,y6,y8,o2,o0,o4,y0,ezr,bzero,t0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j3⟩|q4|q4|q4
       ·linarith only[q4,q1]
       ·linarith only[q6,q4]
       ·linarith only[q5,q8,y4,o2,y9,o8,ezr,erz,q1,y6,o0,o4,y0,q4,bzero,t0]
       ·linarith only[q4,y8,ut,o2,o6,y9,o8,q1,erz,y4,o0,o4,y0,y6,bzero,t0]
       ·linarith only[o6,j3,ut,o2,y9,o8,y4,erz,ezr,q1,o0,o4,y0,ez,bzero,t0]
       ·linarith only[q4,y6,q5,y9,o8,q1,y8,erz,ezr,ut,o0,o4,y0,o2,bzero,t0]
       ·linarith only[q4,y8,o2,erz,y9,o8,ezr,o6,re,q1,ut,o0,o4,y0,bzero,t0]
       ·linarith only[q4,y4,o6,erz,y9,o8,ut,y8,y6,q1,o0,o4,y0,o2,bzero,t0]
      ·linarith only[q5,q0,y6,y9,o8,q1,y8,erz,ezr,ut,o0,o4,y0,o2,bzero,t0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j3⟩|q4|q4|q4
       ·linarith only[q4,q1]
       ·linarith only[q6,q4]
       ·linarith only[q0,o2,y4,erz,y9,o8,ezr,q5,q1,y6,o0,o4,y0,q4,bzero,t0]
       ·linarith only[y8,y4,q1,o6,erz,y9,o8,q4,o2,y6,o0,o4,y0,ut,bzero,t0]
       ·linarith only[erz,y4,ut,ez,y9,o8,o6,j3,ezr,q1,o0,o4,y0,o2,bzero,t0]
       ·linarith only[ezr,y6,q5,y9,o8,erz,q4,y4,q1,o2,o0,o4,y0,y8,bzero,t0]
       ·linarith only[q4,erz,y8,y9,o8,ezr,o6,re,q1,ut,o0,o4,y0,o2,bzero,t0]
       ·linarith only[q4,y4,o6,erz,y9,o8,ut,y8,y6,q1,o0,o4,y0,o2,bzero,t0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j3⟩|q4|q4|q4
       ·linarith only[q4,q1]
       ·linarith only[q6,q4]
       ·linarith only[q0,o2,q5,y4,y9,o8,ezr,erz,q1,y6,o0,o4,y0,q4,bzero,t0]
       ·linarith only[o2,q1,y4,o6,erz,y9,o8,q4,y8,ut,o0,o4,y0,y6,bzero,t0]
       ·linarith only[y6,erz,ez,y9,o8,un,y4,ezr,j3,q1,o0,o4,y0,o6,bzero,t0]
       ·linarith only[erz,q4,q5,ezr,re,y9,o8,o2,q1,ut,o0,o4,y0,y8,bzero,t0]
       ·linarith only[y6,erz,ezr,y4,y9,o8,un,y8,q4,q1,o0,o4,y0,o6,bzero,t0]
       ·linarith only[q4,y4,o6,erz,y9,o8,ut,y8,y6,q1,o0,o4,y0,o2,bzero,t0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,erz,y4,y6,o2,y9,o8,q2,q0,q1,ut,o0,o4,y0,bzero,t0]
      ·linarith only[q5,q8,q2,y6,o2,y9,o8,y4,ezr,q1,o0,o4,y0,erz,bzero,t0]
      ·linarith only[q5,q0,q2,o2,y9,o8,q1,y6,ezr,y4,o0,o4,y0,erz,bzero,t0]
      ·linarith only[q0,q2,ezr,y6,y9,o8,q5,y4,q1,re,o0,o4,y0,erz,bzero,t0]
      ·linarith only[q0,q2,o1,y4,j2,y9,o8,ut,ezr,q1,o0,o4,y0,erz,bzero,t0]
    ·linarith only[q5,q1,ez,o2,j2,y9,o8,erz,y6,re,ut,o0,o4,y0,bzero,t0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q0,q6]
      ·linarith only[q5,q1,ezr,y4,y9,o8,hz.hw,q2,o2,erz,o0,o4,y0,q0,bzero,t0]
      ·linarith only[o6,q0,ez,erz,y6,y9,o8,o2,q1,ut,o0,o4,y0,y4,bzero,t0]
      ·linarith only[ezr,q8,o2,y6,y9,o8,y4,erz,q1,o6,o0,o4,y0,y8,bzero,t0]
      ·linarith only[q5,q0,y4,re,erz,y9,o8,y6,ezr,q1,o0,o4,y0,y8,bzero,t0]
      ·linarith only[q0,y4,o2,o6,ez,y9,o8,erz,ezr,q1,o0,o4,y0,y6,bzero,t0]
      ·linarith only[q0,q1,erz,o6,ez,y9,o8,y4,ezr,re,o0,o4,y0,y6,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q9,erz,q2,y4,y9,o8,o2,ezr,q1,y6,o0,o4,y0,q0,bzero,t0]
      ·linarith only[y8,o6,erz,o2,y4,y9,o8,ut,q0,q1,y6,o0,o4,y0,bzero,t0]
      ·linarith only[q8,erz,o2,y4,y9,o8,o6,ezr,q1,y6,o0,o4,y0,y8,bzero,t0]
      ·linarith only[q5,q0,y4,o2,y9,o8,erz,y8,q1,ut,o0,o4,y0,hz.hw,bzero,t0]
      ·linarith only[q1,o6,y6,erz,y4,y9,o8,y8,q0,ezr,un,o0,o4,y0,bzero,t0]
      ·linarith only[q0,o2,erz,y6,y9,o8,o6,y8,q1,ut,o0,o4,y0,hz.hw,bzero,t0]
     ·linarith only[q5,q2,y4,hz.hw,y9,o8,erz,o2,q1,ut,o0,o4,y0,y8,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,o2,y4,erz,y9,o8,ezr,q5,q1,y6,o0,o4,y0,q0,bzero,t0]
      ·linarith only[o2,y8,y4,o6,erz,y9,o8,q0,y6,q1,o0,o4,y0,ut,bzero,t0]
      ·linarith only[ezr,o2,erz,q8,y4,y9,o8,o6,q1,y6,o0,o4,y0,y8,bzero,t0]
      ·linarith only[o2,erz,q0,y8,y9,o8,hz.hw,q5,q1,ut,o0,o4,y0,y4,bzero,t0]
      ·linarith only[q0,y8,re,o2,y9,o8,erz,o6,q1,ut,o0,o4,y0,ezr,bzero,t0]
      ·linarith only[q0,y8,hz.hw,erz,y9,o8,o6,o2,q1,ut,o0,o4,y0,y6,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,o2,y4,erz,y9,o8,ezr,q5,q1,y6,o0,o4,y0,q0,bzero,t0]
      ·linarith only[o2,q1,y6,o6,y4,y9,o8,q0,y8,ut,o0,o4,y0,erz,bzero,t0]
      ·linarith only[y4,re,ez,erz,y9,o8,ezr,q8,q1,ut,o0,o4,y0,o6,bzero,t0]
      ·linarith only[ezr,y6,y4,y8,y9,o8,q0,q5,o2,q1,o0,o4,y0,erz,bzero,t0]
      ·linarith only[erz,ezr,y8,q0,y9,o8,y6,o6,un,q1,o0,o4,y0,y4,bzero,t0]
      ·linarith only[q0,y8,hz.hw,erz,y9,o8,o6,o2,q1,ut,o0,o4,y0,y6,bzero,t0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q0,q6]
      ·linarith only[q5,q1,ezr,y4,y9,o8,hz.hw,q2,o2,erz,o0,o4,y0,q0,bzero,t0]
      ·linarith only[o6,q0,ez,erz,y6,y9,o8,o2,q1,ut,o0,o4,y0,y4,bzero,t0]
      ·linarith only[y8,q8,o2,y9,o8,y6,erz,ezr,q1,o6,o0,o4,y0,y4,bzero,t0]
      ·linarith only[q5,q0,erz,q1,y6,y9,o8,y4,ez,re,o0,o4,y0,ezr,bzero,t0]
      ·linarith only[q0,y4,o6,ez,y9,o8,o2,erz,ezr,q1,o0,o4,y0,y6,bzero,t0]
      ·linarith only[q0,q1,ez,o6,y6,y9,o8,y4,ezr,re,o0,o4,y0,erz,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,q9,o2,y4,y9,o8,ezr,erz,q1,y6,o0,o4,y0,q0,bzero,t0]
      ·linarith only[o6,y8,o2,ut,y9,o8,y4,q0,q1,erz,o0,o4,y0,hz.hw,bzero,t0]
      ·linarith only[q8,y4,o2,o6,y9,o8,ezr,erz,q1,y6,o0,o4,y0,y8,bzero,t0]
      ·linarith only[q5,q0,y6,o2,y9,o8,erz,y8,q1,ut,o0,o4,y0,hz.hw,bzero,t0]
      ·linarith only[q1,erz,y8,o2,y9,o8,re,o6,q0,ezr,ut,o0,o4,y0,bzero,t0]
      ·linarith only[q0,y8,o2,y6,y9,o8,erz,o6,q1,ut,o0,o4,y0,hz.hw,bzero,t0]
     ·linarith only[q5,q2,y6,hz.hw,y9,o8,erz,o2,q1,ut,o0,o4,y0,y8,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,erz,y4,o2,y9,o8,ezr,q5,q1,y6,o0,o4,y0,q0,bzero,t0]
      ·linarith only[o2,y8,o6,y4,y9,o8,erz,q0,y6,q1,o0,o4,y0,ut,bzero,t0]
      ·linarith only[erz,q8,y4,o2,o6,y9,o8,ezr,q1,y6,o0,o4,y0,y8,bzero,t0]
      ·linarith only[y6,q0,o2,erz,y9,o8,hz.hw,q5,q1,ut,o0,o4,y0,y8,bzero,t0]
      ·linarith only[q0,o2,ezr,re,y9,o8,erz,o6,q1,ut,o0,o4,y0,y8,bzero,t0]
      ·linarith only[q0,o2,hz.hw,y8,y9,o8,erz,o6,q1,ut,o0,o4,y0,y6,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q0,q6]
      ·linarith only[q2,erz,y4,o2,y9,o8,ezr,q5,q1,y6,o0,o4,y0,q0,bzero,t0]
      ·linarith only[o2,q1,y4,o6,y9,o8,erz,q0,y6,ut,o0,o4,y0,y8,bzero,t0]
      ·linarith only[y4,ezr,re,ez,y9,o8,ut,erz,q8,q1,o0,o4,y0,o6,bzero,t0]
      ·linarith only[o2,erz,hz.hw,y6,y9,o8,q0,q5,q1,ut,o0,o4,y0,y8,bzero,t0]
      ·linarith only[y6,y8,q0,y4,y9,o8,erz,o6,q1,un,o0,o4,y0,ezr,bzero,t0]
      ·linarith only[q0,o2,y8,hz.hw,y9,o8,erz,o6,q1,ut,o0,o4,y0,y6,bzero,t0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q3|⟨q3,j0,j9⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[kwz,q1,y6,ez,tf]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[y5,ez,kwz,y9,o8,o1,kz,y3,ut,o0,o4,y0,q3,bzero,q2]
     ·rcases h.neg hz with q0|⟨q0,q8⟩
      ·rcases h.vCases with q4|⟨q4,j3,f6,f7,f8,f9⟩
       ·rcases h.zeros60 with ⟨j6,j1⟩|⟨j6,j1⟩|⟨j6,j1,j4,j7⟩|⟨j6,j1,j4,j7⟩|⟨j6,j1,j4,j7⟩|⟨j6,j1,j4,j7⟩|⟨j6,j1,j4,j7⟩
        ·linarith only[j6,q3]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f3|f3
         ·rcases step53 r (32) with j8|j8
          ·linarith only[q3,j8,q1,q4,y9,o8,kwz,o1,y3,h.q.hK,ut,o0,o4,y0,bzero]
          ·linarith only[q4,y5,j8,ay,y9,o8,j1,o1,y3,q3,ut,o0,o4,y0,f3,bzero,q2]
         ·rcases step53 k (0) with j8|j8
          ·linarith only[t1,j8,y6,y9,o9,q1,y4,y3,q3,ut,o0,o4,y0,bzero,q2]
          ·linarith only[q4,ez,q1,o1,y9,o8,j8,y3,q3,ut,o0,o4,y0,bzero,q2]
        ·linarith only[ez,o1,t1,j1,y9,o9,j4,h.pay.floor,y5,q3,ut,o0,o4,y0,bzero,tf]
        ·linarith only[j7,ez,t1,j1,y9,o9,j4,y5,q3,ut,o0,o4,y0,o1,bzero,tf]
        ·linarith only[ez,o1,t1,j1,y9,o9,j4,h.pay.floor,y5,q3,ut,o0,o4,y0,bzero,tf]
        ·linarith only[o1,q4,t1,j1,y9,o9,j7,j4,q3,ut,o0,o4,y0,y5,bzero,tf]
        ·linarith only[y5,ez,t1,j1,y9,o9,j7,j4,q3,ut,o0,o4,y0,o1,bzero,tf]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[q0,q4,ut,o1,y9,o9,t1,y3,ez,o0,o4,y0,q3,bzero,tf]
      ·rcases h.vCases with q4|⟨q4,j3,f6,f7,f8,f9⟩
       ·linarith only[q0,q1,y9,o8,o1,ut,y3,q3,q4,o0,o4,y0,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[ut,q4,o1,y9,o8,kz,q8,y3,q3,ez,o0,o4,y0,bzero,tf]
   ·rcases h.uCases with q1|⟨q1,q6,j2,q5,f4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[kwz,y6,q2,ez,tf]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[q3,q1,q0]
      ·linarith only[q0,un,h.q.hK,q2,j0,y9,o8,kwz,o1,y3,bone,o0,o4,y0,y5]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[kwz,y6,ez,q0,tf]
      ·linarith only[y5,q9,q0,o1,y9,o8,f4,bone,av,j0,o0,o4,y0,um,bzero,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pos;have y4:=h.q.he.1;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f1,f0⟩|⟨f1,f0⟩
  ·rcases hf with q3|q3
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,h.so,q3,o1,av,y9,h.b0,ie,h.q.ha,y3,bone,o0,o4,f0,y4,bzero,hg]
    ·linarith only[h.so,q1,ie,o1,y9,h.bi,f1,y3,uv,bone,o0,o4,f0,y4,bzero,hg]
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,h.q.hv.1,h.so,h.q.ha,o1,y9,h.b0,y4,f1,y3,av,bone,o0,o4,f0,bzero,hg]
    ·linarith only[h.so,q1,ie,o1,y9,h.bi,f1,y3,uv,bone,o0,o4,f0,y4,bzero,hg]
  ·linarith only[h.so,f1,y9,her,gr,h.bi,o1,ie,y3,bone,o0,o4,f0,um,bzero,y4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pos;have y4:=h.q.he.1;have y6:=h.q.hv.1;have y9:=h.q.hc;have o1:=h.q.hi;have o8:=h.bi;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[hk,y4,t1,h.q.ha,q3,y9,h.b0,y6,o1,y3,av,bone,wax0,hX,wax1,lmu,bzero,hg]
    ·linarith only[t1,hk,o1,q3,y9,o8,ie,y3,uv,bone,wax0,hX,wax1,lmu,y4,bzero,hg]
   ·rcases nu with q3|q3
    ·linarith only[hk,y4,t1,h.q.ha,q3,y9,h.b0,y6,o1,y3,av,bone,hg,wax0,wax3,xmu,bzero,wax1]
    ·linarith only[t1,hk,o1,q3,y9,o8,ie,y3,uv,bone,hg,wax0,wax3,xmu,y4,bzero,wax1]
   ·rcases nu with q3|q3
    ·linarith only[hk,y4,t1,h.q.ha,wax0,y9,h.b0,y6,o1,y3,av,bone,hg,q3,xmu,lmu,bzero,wax3]
    ·linarith only[t1,hk,o1,wax0,y9,o8,ie,y3,uv,bone,hg,q3,xmu,lmu,y4,bzero,wax3]
   ·rcases nu with q3|q3
    ·linarith only[hk,y4,t1,ie,q3,y9,h.b0,un,o1,y3,av,bone,h.q.hr,cm,xmu,lmu,bzero,wax2]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[t1,hk,o1,q7,o8,y4,ie,y3,ur,q1,wax1,cm,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,h.q.hs,y4,q1,o1,q7,o8,y6,y3,bone,un,wax1,cm,wax0,rv,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[hk,y4,t1,h.q.ha,q3,o1,h.b0,y6,cm,y3,av,bone,y,xmu,h.q.hr,lmu,bzero,q7]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[t1,hk,o1,q3,ie,o8,cm,y3,uv,bone,y,q1,xmu,lmu,y4,bzero,q7]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[q2,q7]
     ·linarith only[ur,q1,re,ue,ie,q3,o8,t1,o1,y3,bone,uk,q9,xmu,y,bzero,q7]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[ur,q1,re,ue,ie,uk,xmu,o8,t1,o1,y3,q0,q6,q9,y,bzero,q2]
      ·linarith only[q1,re,h.q.hK,ie,q3,xmu,o8,t1,o1,y3,bone,un,h.q.hr,q0,q9,y,q2]
     ·linarith only[ur,q1,re,ue,ie,q9,q3,o8,t1,o1,y3,bone,uk,xmu,y,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pos;have y4:=h.q.he.1;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o3:=h.q.ha;have o4:=h.q.hX;have o8:=h.bi;have o9:=h.b0;have t1:=h.so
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
   ·linarith only[hw,high.eq,o9,y8,y6,t1,o3,wax0,hg]
   ·linarith only[y6,o3,y8,wax0,o9,hw,t1,high.eq,hg]
   ·linarith only[hw,y6,bone,av,ie,t1,y9,o9,o3,hg,high.eq,y3,wax1,o4,wax2,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·linarith only[y6,high.eq,t1,y4,o1,y9,o9,av,hg,y3,q3,un,o0,o4,wax1,bzero,wax0]
    ·linarith only[q3,high.eq,bone,t1,y4,o1,y9,o9,un,hg,y3,y6,o0,o4,wax1,av,wax0]
   ·linarith only[o9,high.eq,t1,y4,o1,y9,y6,y3,hg,av,bone,un,wax1,wax2,wax3,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·rcases step53 r (89) with q1|q1
     ·linarith only[y6,t1,q1,o3,high.eq,y9,o9,y3,hg,ie,av,q3,o0,wax1,wax2,bzero,wax0]
     ·rcases h.uCases with q2|⟨q2,q9,f5,g0,g1⟩
      ·rcases h.vCases with q0|⟨q0,q8,g3,g4,g5,g6⟩
       ·rcases step53 k (83) with q4|q4
        ·linarith only[ie,y3,y6,q4,q7,o9,cm,q1,t1,q2,q3,o0,wax1,wax2,bzero,wax0]
        ·linarith only[y4,o1,q1,q2,q7,o8,q0,cm,y3,q4,q3,o0,wax1,wax2,bzero,wax0]
       ·linarith only[ie,high.eq,o1,t1,q8,y3,y9,q0,o9,hg,q2,q3,o0,wax1,wax2,bzero,wax0]
      ·rcases step53 r (91) with q0|q0
       ·linarith only[high.eq,t1,f5,y6,y9,q0,ie,hg,o9,um,q3,o0,wax1,wax2,y3,bzero,wax0]
       ·linarith only[q0,y6,t1,uv,q7,cm,o1,y4,o8,q3,o0,wax1,wax2,y3,bzero,wax0]
    ·linarith only[t1,o1,bone,y4,high.eq,y9,o9,y3,hg,q3,un,y6,o0,wax1,wax2,av,wax0]
   ·rcases h.mains60 high with ⟨q3,j0⟩|⟨q3,j0,j9,j5⟩|⟨q3,j0,j9,j5⟩|⟨q3,j0,j9,j5,g2⟩|⟨q3,j0,j9,j5,g2⟩
    ·linarith only[j0,o1,y4,o3,lm,q7,o8,ie,cm,high.eq,bone,av,wax1,o4,wax2,q3,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
     ·rcases step53 p (373) with q2|q2
      ·linarith only[j5,y6,y8,j0,q2,high.eq,q7,h.q.he.2,q1,wax0]
      ·linarith only[av,j9,q1,o3,high.eq,y9,o8,hg,q2,y8,q3,y6,wax1,o4,wax2,bzero,wax0]
     ·rcases h.vCases with q2|⟨q2,q9,f5,g0,g1,g7⟩
      ·rcases step53 p (399) with q0|q0
       ·linarith only[j5,high.eq,q2,q0,ie,q7,o8,j0,cm,q3,ut,wax1,o4,wax2,q1,bzero,wax0]
       ·linarith only[y4,high.eq,o1,q1,q7,o8,cm,q0,ie,q3,ut,wax1,o4,wax2,j0,bzero,wax0]
      ·linarith only[j5,high.eq,high.w2,q2,o1,q7,o8,ie,cm,uv,q3,wax1,o4,wax2,q9,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q6,j2,q5,f4,g8⟩
     ·linarith only[j5,cm,o3,lm,q7,o8,o1,j0,q1,q3,ut,wax1,o4,wax2,high.eq,bzero,wax0]
     ·linarith only[o1,j9,high.w2,h.q.he.2,q1,q6]
    ·linarith only[j5,y6,cm,high.eq,lm,j0,q7,o8,y4,q3,ut,wax1,o4,wax2,ie,bzero,wax0]
    ·linarith only[j5,y4,y6,j0,high.eq,q7,o8,cm,lm,q3,ut,wax1,o4,wax2,ie,bzero,wax0]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,y6,lm,high.eq,ie,q7,o8,y4,cm,high.w2,av,bone,o0,o4,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,ie,lm,y6,high.eq,q7,o8,y4,cm,high.w2,av,bone,o0,o4,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y4,f2,o1,lm,o9,ie,t1,y3,bone,un,o0,o4,y,bzero,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,f2,y4,o1,lm,high.eq,o9,ie,t1,y3,bone,un,o0,o4,y,bzero,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y4,o1,f2,lm,o9,ie,t1,y3,bone,un,o0,o4,y,bzero,q7]
