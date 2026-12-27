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
theorem F301e1r6144g6:RulesB72 .f 128 ⟨654157775120768813797632,589341894171361579625088,-695068359065351941552640,135981316344622137780704,428356087391324104779296,-564337403735946242560000,-42778846305779723545760,0,90125835602092057524493,0,13272279758396780032000,-65028893817960356967232,-290215623092837178599546,0,23258884482672323145536,12253137171824640906934,5347355788222465443220⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pos;have y9:=h.q.he.1;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o6:=h.q.hr;have o8:=h.q.hX;have t1:=h.limit;have t3:=h.bi;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
   ·linarith only[t0,ue,o5,erz,o3,t3,ezr,y8,h.pay.pole.1,q4,l0,x0,y0,bzero]
   ·linarith only[t0,re,erz,ezr,o3,t3,o5,y8,bone,un,l0,x0,y0,q4]
  ·rcases h.noGPay with q4|⟨q4,j2⟩|q4
   ·linarith only[hz.hw,y9,az,q4,t4,o1,o2,t5,t0]
   ·linarith only[j2,hz.hw,ez,az,o6,o3,t3,erz,o2,bone,ezr,o4,o8,y0,q4,t0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j6,q5⟩|⟨q1,q6,j6,q5⟩|⟨q1,q6,j6,q5⟩|⟨q1,q6,j6,q5⟩|⟨q1,q6,j6,q5⟩
    ·linarith only[q6,hz.hw,ez,az,o6,o3,t3,un,o2,bone,o4,o8,y0,ezr,q1,t0]
    ·linarith only[q4,t1,ez,ezr,q1,o3,t3,q6,un,re,o4,o8,y0,o5,bzero,t0]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·linarith only[q5,ezr,o1,erz,o3,t3,hz.hw,o6,q1,o2,o4,o8,y0,q2,bzero,t0]
     ·linarith only[q2,erz,t1,o3,t3,hz.hw,o2,y9,q1,ut,o4,o8,y0,o6,bzero,t0]
     ·linarith only[q2,o1,erz,o3,t3,ezr,t1,q9,q1,o6,o4,o8,y0,y9,bzero,t0]
     ·linarith only[q2,o2,o1,ezr,q1,o3,t3,erz,y9,j6,ut,o4,o8,y0,bzero,t0]
     ·linarith only[q2,q1,o6,o3,t3,y9,erz,o1,ezr,o2,o4,o8,y0,t1,bzero,t0]
     ·linarith only[q2,q1,t1,erz,o2,o3,t3,y9,o1,o6,o4,o8,y0,ezr,bzero,t0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·linarith only[q1,q3]
       ·linarith only[q6,q3]
       ·linarith only[q5,o6,y9,erz,o3,t3,ezr,q0,q1,o1,o4,o8,y0,q3,bzero,t0]
       ·linarith only[q3,erz,ez,o6,y9,o3,t3,o1,q1,ut,o4,o8,y0,t1,bzero,t0]
       ·linarith only[q3,o1,j3,y9,o3,t3,ezr,t1,q1,o6,o4,o8,y0,erz,bzero,t0]
       ·linarith only[q3,o1,q5,ezr,o3,t3,y9,erz,q1,un,o4,o8,y0,o2,bzero,t0]
       ·linarith only[q3,q1,re,t1,o3,t3,erz,ezr,y9,o2,o4,o8,y0,o1,bzero,t0]
       ·linarith only[q3,q1,y9,t1,erz,o3,t3,o1,o2,o6,o4,o8,y0,ezr,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q5,q8,y9,o6,o3,t3,ezr,erz,q1,o1,o4,o8,y0,q3,bzero,t0]
       ·linarith only[q3,o2,ut,o6,t1,o3,t3,q1,erz,y9,o4,o8,y0,o1,bzero,t0]
       ·linarith only[t1,j3,ut,o6,o3,t3,y9,erz,ezr,q1,o4,o8,y0,ez,bzero,t0]
       ·linarith only[q3,o1,q5,o3,t3,q1,o2,erz,ezr,ut,o4,o8,y0,o6,bzero,t0]
       ·linarith only[q3,o2,o6,erz,o3,t3,ezr,t1,re,q1,ut,o4,o8,y0,bzero,t0]
       ·linarith only[q3,y9,t1,erz,o3,t3,ut,o2,o1,q1,o4,o8,y0,o6,bzero,t0]
      ·linarith only[q5,q0,o1,o3,t3,q1,o2,erz,ezr,ut,o4,o8,y0,o6,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q0,o6,y9,erz,o3,t3,ezr,q5,q1,o1,o4,o8,y0,q3,bzero,t0]
       ·linarith only[o2,y9,q1,t1,erz,o3,t3,q3,o6,o1,o4,o8,y0,ut,bzero,t0]
       ·linarith only[erz,y9,ut,ez,o3,t3,t1,j3,ezr,q1,o4,o8,y0,o6,bzero,t0]
       ·linarith only[ezr,o1,q5,o3,t3,erz,q3,y9,q1,o6,o4,o8,y0,o2,bzero,t0]
       ·linarith only[q3,erz,o2,o3,t3,ezr,t1,re,q1,ut,o4,o8,y0,o6,bzero,t0]
       ·linarith only[q3,y9,t1,erz,o3,t3,ut,o2,o1,q1,o4,o8,y0,o6,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q0,o6,q5,y9,o3,t3,ezr,erz,q1,o1,o4,o8,y0,q3,bzero,t0]
       ·linarith only[o6,q1,y9,t1,erz,o3,t3,q3,o2,ut,o4,o8,y0,o1,bzero,t0]
       ·linarith only[o1,erz,ez,o3,t3,un,y9,ezr,j3,q1,o4,o8,y0,t1,bzero,t0]
       ·linarith only[erz,q3,q5,ezr,o1,o3,t3,o6,q1,ut,o4,o8,y0,o2,bzero,t0]
       ·linarith only[o1,erz,ezr,y9,o3,t3,un,o2,q3,q1,o4,o8,y0,t1,bzero,t0]
       ·linarith only[q3,y9,t1,erz,o3,t3,ut,o2,o1,q1,o4,o8,y0,o6,bzero,t0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,erz,y9,o1,o6,o3,t3,q2,q0,q1,ut,o4,o8,y0,bzero,t0]
      ·linarith only[q5,q8,q2,o1,o6,o3,t3,y9,ezr,q1,o4,o8,y0,erz,bzero,t0]
      ·linarith only[q5,q0,q2,o6,o3,t3,q1,o1,ezr,y9,o4,o8,y0,erz,bzero,t0]
      ·linarith only[q0,q2,ezr,o1,o3,t3,q5,y9,q1,re,o4,o8,y0,erz,bzero,t0]
      ·linarith only[q0,q2,o5,y9,j6,o3,t3,ut,ezr,q1,o4,o8,y0,erz,bzero,t0]
    ·linarith only[q5,q1,ez,o6,j6,o3,t3,erz,o1,re,ut,o4,o8,y0,bzero,t0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q0,q6]
      ·linarith only[q5,q1,ezr,y9,o3,t3,hz.hw,q2,o6,erz,o4,o8,y0,q0,bzero,t0]
      ·linarith only[t1,q0,ez,erz,o1,o3,t3,o6,q1,ut,o4,o8,y0,y9,bzero,t0]
      ·linarith only[ezr,q8,o6,o1,o3,t3,y9,erz,q1,t1,o4,o8,y0,o2,bzero,t0]
      ·linarith only[q5,q0,y9,re,erz,o3,t3,o1,ezr,q1,o4,o8,y0,o2,bzero,t0]
      ·linarith only[q0,y9,o6,t1,ez,o3,t3,erz,ezr,q1,o4,o8,y0,o1,bzero,t0]
      ·linarith only[q0,q1,erz,t1,ez,o3,t3,y9,ezr,re,o4,o8,y0,o1,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q9,erz,q2,y9,o3,t3,o6,ezr,q1,o1,o4,o8,y0,q0,bzero,t0]
      ·linarith only[o2,t1,erz,o6,y9,o3,t3,ut,q0,q1,o1,o4,o8,y0,bzero,t0]
      ·linarith only[q8,erz,o6,y9,o3,t3,t1,ezr,q1,o1,o4,o8,y0,o2,bzero,t0]
      ·linarith only[q5,q0,y9,o6,o3,t3,erz,o2,q1,ut,o4,o8,y0,hz.hw,bzero,t0]
      ·linarith only[q1,t1,o1,erz,y9,o3,t3,o2,q0,ezr,un,o4,o8,y0,bzero,t0]
      ·linarith only[q0,o6,erz,o1,o3,t3,t1,o2,q1,ut,o4,o8,y0,hz.hw,bzero,t0]
     ·linarith only[q5,q2,y9,hz.hw,o3,t3,erz,o6,q1,ut,o4,o8,y0,o2,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,o6,y9,erz,o3,t3,ezr,q5,q1,o1,o4,o8,y0,q0,bzero,t0]
      ·linarith only[o6,o2,y9,t1,erz,o3,t3,q0,o1,q1,o4,o8,y0,ut,bzero,t0]
      ·linarith only[ezr,o6,erz,q8,y9,o3,t3,t1,q1,o1,o4,o8,y0,o2,bzero,t0]
      ·linarith only[o6,erz,q0,o2,o3,t3,hz.hw,q5,q1,ut,o4,o8,y0,y9,bzero,t0]
      ·linarith only[q0,o2,re,o6,o3,t3,erz,t1,q1,ut,o4,o8,y0,ezr,bzero,t0]
      ·linarith only[q0,o2,hz.hw,erz,o3,t3,t1,o6,q1,ut,o4,o8,y0,o1,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,o6,y9,erz,o3,t3,ezr,q5,q1,o1,o4,o8,y0,q0,bzero,t0]
      ·linarith only[o6,q1,o1,t1,y9,o3,t3,q0,o2,ut,o4,o8,y0,erz,bzero,t0]
      ·linarith only[y9,re,ez,erz,o3,t3,ezr,q8,q1,ut,o4,o8,y0,t1,bzero,t0]
      ·linarith only[ezr,o1,y9,o2,o3,t3,q0,q5,o6,q1,o4,o8,y0,erz,bzero,t0]
      ·linarith only[erz,ezr,o2,q0,o3,t3,o1,t1,un,q1,o4,o8,y0,y9,bzero,t0]
      ·linarith only[q0,o2,hz.hw,erz,o3,t3,t1,o6,q1,ut,o4,o8,y0,o1,bzero,t0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q0,q6]
      ·linarith only[q5,q1,ezr,y9,o3,t3,hz.hw,q2,o6,erz,o4,o8,y0,q0,bzero,t0]
      ·linarith only[t1,q0,ez,erz,o1,o3,t3,o6,q1,ut,o4,o8,y0,y9,bzero,t0]
      ·linarith only[o2,q8,o6,o3,t3,o1,erz,ezr,q1,t1,o4,o8,y0,y9,bzero,t0]
      ·linarith only[q5,q0,erz,q1,o1,o3,t3,y9,ez,re,o4,o8,y0,ezr,bzero,t0]
      ·linarith only[q0,y9,t1,ez,o3,t3,o6,erz,ezr,q1,o4,o8,y0,o1,bzero,t0]
      ·linarith only[q0,q1,ez,t1,o1,o3,t3,y9,ezr,re,o4,o8,y0,erz,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,q9,o6,y9,o3,t3,ezr,erz,q1,o1,o4,o8,y0,q0,bzero,t0]
      ·linarith only[t1,o2,o6,ut,o3,t3,y9,q0,q1,erz,o4,o8,y0,hz.hw,bzero,t0]
      ·linarith only[q8,y9,o6,t1,o3,t3,ezr,erz,q1,o1,o4,o8,y0,o2,bzero,t0]
      ·linarith only[q5,q0,o1,o6,o3,t3,erz,o2,q1,ut,o4,o8,y0,hz.hw,bzero,t0]
      ·linarith only[q1,erz,o2,o6,o3,t3,re,t1,q0,ezr,ut,o4,o8,y0,bzero,t0]
      ·linarith only[q0,o2,o6,o1,o3,t3,erz,t1,q1,ut,o4,o8,y0,hz.hw,bzero,t0]
     ·linarith only[q5,q2,o1,hz.hw,o3,t3,erz,o6,q1,ut,o4,o8,y0,o2,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,erz,y9,o6,o3,t3,ezr,q5,q1,o1,o4,o8,y0,q0,bzero,t0]
      ·linarith only[o6,o2,t1,y9,o3,t3,erz,q0,o1,q1,o4,o8,y0,ut,bzero,t0]
      ·linarith only[erz,q8,y9,o6,t1,o3,t3,ezr,q1,o1,o4,o8,y0,o2,bzero,t0]
      ·linarith only[o1,q0,o6,erz,o3,t3,hz.hw,q5,q1,ut,o4,o8,y0,o2,bzero,t0]
      ·linarith only[q0,o6,ezr,re,o3,t3,erz,t1,q1,ut,o4,o8,y0,o2,bzero,t0]
      ·linarith only[q0,o6,hz.hw,o2,o3,t3,erz,t1,q1,ut,o4,o8,y0,o1,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q0,q6]
      ·linarith only[q2,erz,y9,o6,o3,t3,ezr,q5,q1,o1,o4,o8,y0,q0,bzero,t0]
      ·linarith only[o6,q1,y9,t1,o3,t3,erz,q0,o1,ut,o4,o8,y0,o2,bzero,t0]
      ·linarith only[y9,ezr,re,ez,o3,t3,ut,erz,q8,q1,o4,o8,y0,t1,bzero,t0]
      ·linarith only[o6,erz,hz.hw,o1,o3,t3,q0,q5,q1,ut,o4,o8,y0,o2,bzero,t0]
      ·linarith only[o1,o2,q0,y9,o3,t3,erz,t1,q1,un,o4,o8,y0,ezr,bzero,t0]
      ·linarith only[q0,o6,o2,hz.hw,o3,t3,erz,t1,q1,ut,o4,o8,y0,o1,bzero,t0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q4|⟨q4,j2,j9⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[kwz,q1,o1,ez,tf]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[o0,ez,kwz,o3,t3,o5,kz,y8,ut,o4,o8,y0,q4,bzero,q2]
     ·rcases h.neg hz with q0|⟨q0,q8⟩
      ·rcases h.vCases with q3|⟨q3,j3,f5,f7,f6,g0⟩
       ·rcases h.zeros60 with ⟨j0,j1⟩|⟨j0,j1⟩|⟨j0,j1,j4,f0⟩|⟨j0,j1,j4,f0⟩|⟨j0,j1,j4,f0⟩|⟨j0,j1,j4,f0⟩|⟨j0,j1,j4,f0⟩
        ·linarith only[j0,q4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
         ·rcases step53 r (32) with j7|j7
          ·linarith only[q4,j7,q1,q3,o3,t3,kwz,o5,y8,h.q.hK,ut,o4,o8,y0,bzero]
          ·linarith only[q3,o0,j7,ay,o3,t3,j1,o5,y8,q4,ut,o4,o8,y0,j5,bzero,q2]
         ·rcases step53 k (0) with j7|j7
          ·linarith only[t5,j7,o1,o3,t4,q1,y9,y8,q4,ut,o4,o8,y0,bzero,q2]
          ·linarith only[q3,ez,q1,o5,o3,t3,j7,y8,q4,ut,o4,o8,y0,bzero,q2]
        ·linarith only[ez,o5,t5,j1,o3,t4,j4,h.pay.floor,o0,q4,ut,o4,o8,y0,bzero,tf]
        ·linarith only[f0,ez,t5,j1,o3,t4,j4,o0,q4,ut,o4,o8,y0,o5,bzero,tf]
        ·linarith only[ez,o5,t5,j1,o3,t4,j4,h.pay.floor,o0,q4,ut,o4,o8,y0,bzero,tf]
        ·linarith only[o5,q3,t5,j1,o3,t4,f0,j4,q4,ut,o4,o8,y0,o0,bzero,tf]
        ·linarith only[o0,ez,t5,j1,o3,t4,f0,j4,q4,ut,o4,o8,y0,o5,bzero,tf]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
        linarith only[q0,q3,ut,o5,o3,t4,t5,y8,ez,o4,o8,y0,q4,bzero,tf]
      ·rcases h.vCases with q3|⟨q3,j3,f5,f7,f6,g0⟩
       ·linarith only[q0,q1,o3,t3,o5,ut,y8,q4,q3,o4,o8,y0,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
        linarith only[ut,q3,o5,o3,t3,kz,q8,y8,q4,ez,o4,o8,y0,bzero,tf]
   ·rcases h.uCases with q1|⟨q1,q6,j6,q5,f2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[kwz,o1,q2,ez,tf]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[q4,q1,q0]
      ·linarith only[q0,un,h.q.hK,q2,j2,o3,t3,kwz,o5,y8,bone,o4,o8,y0,o0]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith only[q4,q2]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[kwz,o1,ez,q0,tf]
      ·linarith only[o0,q9,q0,o5,o3,t3,f2,bone,av,j2,o4,o8,y0,um,bzero,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pos;have o0:=h.q.he.2;have o2:=h.q.hv.2;have o4:=h.q.hL;have o5:=h.q.hi;have o8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f3,f1⟩|⟨f3,f1⟩
  ·rcases hf with q4|q4
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,h.so,q4,o5,av,h.q.hc,h.b0,o0,o2,y8,un,bone,o4,o8,f1,bzero,hg]
    ·linarith only[h.so,q1,o0,o5,o2,h.q.hc,h.bi,f3,y8,uv,bone,o4,o8,f1,bzero,hg]
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,o0,h.so,h.q.hv.1,av,h.q.hc,h.b0,o5,f3,y8,bone,un,o4,o8,f1,bzero,hg]
    ·linarith only[h.so,q1,o0,o5,o2,h.q.hc,h.bi,f3,y8,uv,bone,o4,o8,f1,bzero,hg]
  ·linarith only[h.so,f3,o2,o5,her,gr,h.bi,o0,y8,uv,bone,o4,o8,f1,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pos;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o5:=h.q.hi;have t3:=h.bi;have t5:=h.so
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
    ·linarith only[hk,o5,t5,o1,q4,o3,h.b0,o0,av,y8,bone,un,wax0,hX,wax1,lmu,bzero,hg]
    ·linarith only[t5,hk,o2,o5,q4,o3,t3,o0,y8,uv,bone,wax0,hX,wax1,lmu,bzero,hg]
   ·rcases nu with q4|q4
    ·linarith only[hk,o5,t5,o1,q4,o3,h.b0,o0,av,y8,bone,un,hg,wax0,wax3,xmu,bzero,wax1]
    ·linarith only[t5,hk,o2,o5,q4,o3,t3,o0,y8,uv,bone,hg,wax0,wax3,xmu,bzero,wax1]
   ·rcases nu with q4|q4
    ·linarith only[hk,o5,t5,o1,wax0,o3,h.b0,o0,av,y8,bone,un,hg,q4,xmu,lmu,bzero,wax3]
    ·linarith only[t5,hk,o2,o5,wax0,o3,t3,o0,y8,uv,bone,hg,q4,xmu,lmu,bzero,wax3]
   ·rcases nu with q4|q4
    ·linarith only[hk,o5,t5,rv,q4,o3,h.b0,o0,av,y8,bone,un,re,cm,xmu,lmu,bzero,wax2]
    ·rcases h.vCases with q1|⟨q1,q6,j6,q5,f2,g1⟩
     ·rcases nearDiv53 nuq with q2|⟨q2,q9⟩
      ·linarith only[t5,hk,o5,q1,q4,q7,t3,o0,y8,bone,wax1,cm,wax0,q2,um,bzero,wax2]
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·rcases h.uCases with q3|⟨q3,j3,f5,f7,f6⟩
        ·rcases step53 k (0) with j0|j0
         ·linarith only[hk,re,q1,j0,h.b0,q7,h.q.hs,t5,q3,y8,q0,wax1,cm,wax0,bzero,wax2]
         ·linarith only[hk,q3,q1,ue,q7,t3,o5,y8,o0,q0,wax1,cm,wax0,j0,bzero,wax2]
        ·rcases h.fix with j0|⟨j0,j1,j4⟩
         ·linarith only[j3,j0]
         ·rcases h.cash67 with j5|⟨j5,f8⟩
          ·linarith only[j3,j5]
          ·linarith only[j3,o0,f6,j4,q7,t3,uv,f8,ur,hk,wax1,cm,wax0,f5,q0,bzero,wax2]
       ·linarith only[re,o5,q1,hk,q7,t3,t5,o0,y8,bone,un,wax1,cm,wax0,q0,wax2]
     ·have vr:=hv q1
      rcases nearDiv53 nuq with q2|⟨q2,q9⟩
      ·linarith only[t5,hk,o2,q4,q7,t3,o5,o0,y8,uv,f2,wax1,cm,wax0,q2,bzero,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
       ·linarith only[vr,o0,q0]
       ·linarith only[q0,ie,o5,o0,q7,t3,t5,y8,uv,f2,wax1,cm,wax0,hk,bzero,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q4|q4
   ·linarith only[hk,o5,t5,o1,q4,av,h.b0,o0,cm,y8,bone,un,y,xmu,re,lmu,bzero,q7]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[t5,hk,o2,o5,q4,o0,t3,cm,y8,uv,bone,y,q1,xmu,lmu,bzero,q7]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[q2,q7]
     ·linarith only[hk,q1,o5,rv,ue,t3,t5,o0,y8,bone,q6,q9,xmu,y,uv,bzero,q7]
     ·rcases h.vCases with q0|⟨q0,q8,g6,g7,g2,g8⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·rcases h.uCases with j0|⟨j0,j1,j4,f0,g3⟩
        ·rcases step53 k (0) with j5|j5
         ·linarith only[hk,q1,re,q0,j5,h.b0,xmu,h.q.hs,t5,j0,y8,q3,q6,q9,y,bzero,q2]
         ·linarith only[hk,q1,j0,q0,ue,xmu,t3,o5,y8,o0,q3,q6,j5,q9,y,bzero,q2]
        ·rcases h.fix with j5|⟨j5,f8,g4⟩
         ·linarith only[j1,j5]
         ·rcases h.cash67 with j7|⟨j7,g5⟩
          ·linarith only[j1,j7]
          ·linarith only[j1,q1,o0,g3,g4,xmu,t3,uv,g5,ur,hk,q6,j4,q9,y,q3,bzero,q2]
       ·linarith only[q1,re,o5,q0,hk,xmu,t3,t5,o0,y8,bone,un,q6,q3,q9,y,q2]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·linarith only[vr,o0,q3]
       ·linarith only[q1,q3,ie,o5,o0,xmu,t3,t5,y8,uv,g2,q6,hk,q9,y,bzero,q2]
     ·linarith only[hk,q1,o5,rv,q9,ue,t3,t5,o0,y8,bone,q6,xmu,y,uv,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pos;have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o8:=h.q.hX;have t3:=h.bi;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f4⟩|⟨q7,f4⟩|⟨q7,f4⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,t4,o2,o1,t5,h.q.ha,wax0,hg]
   ·linarith only[o1,h.q.ha,o2,wax0,t4,hw,t5,high.eq,hg]
   ·linarith only[hw,o1,bone,av,la,o0,o3,t4,t5,hg,high.eq,y8,wax1,o8,wax2,bzero,wax0]
   ·linarith only[o0,high.eq,t5,la,o5,o3,t4,av,hg,y8,bone,o1,o4,o8,wax1,bzero,wax0]
   ·linarith only[t4,high.eq,t5,la,o5,o3,o0,y8,hg,av,bone,o1,wax1,wax2,wax3,bzero,wax0]
   ·rcases h.uCases with q4|⟨q4,j2,j9,j8,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (44) with q2|q2
      ·linarith only[la,o1,o0,o2,high.eq,o3,t4,y8,hg,q2,av,q1,o4,wax1,wax2,bzero,wax0]
      ·linarith only[hg,high.eq,q2,o0,av,la,o3,o5,t4,y8,q1,q4,o4,wax1,wax2,bzero,wax0]
     ·linarith only[o1,o5,bone,la,high.eq,o3,t4,y8,hg,q1,un,o0,o4,wax1,wax2,av,wax0]
    ·linarith only[uv,t5,y8,o5,j9,high.eq,o3,hg,o0,bone,o1,o4,wax1,wax2,t4,bzero,wax0]
   ·rcases h.mains60 high with ⟨q4,j2⟩|⟨q4,j2,j9,j8⟩|⟨q4,j2,j9,j8⟩|⟨q4,j2,j9,j8,f9⟩|⟨q4,j2,j9,j8,f9⟩
    ·linarith only[j2,av,o2,high.w2,lm,q7,t3,o0,cm,high.eq,bone,un,wax1,o8,wax2,q4,wax0]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[j8,j9,o0,o1,high.eq,q7,t3,cm,ie,q4,ut,wax1,o8,wax2,q1,bzero,wax0]
     ·rcases h.vCases with q2|⟨q2,q9,g9,y1,y2,y3⟩
      ·rcases step53 k (106) with q0|q0
       ·linarith only[q0,lm,high.w2,o2,o0,q7,t3,cm,q1,high.eq,av,q4,wax1,o8,wax2,bzero,wax0]
       ·linarith only[j8,q2,j9,q0,h.q.ha,high.eq,q7,t3,cm,o0,q4,ut,wax1,o8,wax2,bzero,wax0]
      ·linarith only[j8,q2,cm,high.eq,high.w2,o2,q7,t3,o0,uv,q4,wax1,o8,wax2,q9,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q6,j6,q5,f2,g1⟩
     ·linarith only[j8,cm,h.q.ha,lm,q7,t3,o0,j2,q1,q4,ut,wax1,o8,wax2,high.eq,bzero,wax0]
     ·linarith only[o5,j9,high.w2,o0,q1,q6]
    ·linarith only[j8,o1,cm,high.eq,lm,j2,q7,t3,o0,q4,ut,wax1,o8,wax2,ie,bzero,wax0]
    ·linarith only[j8,o0,o1,j2,high.eq,q7,t3,cm,lm,q4,ut,wax1,o8,wax2,ie,bzero,wax0]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,o1,lm,o0,high.eq,q7,t3,av,cm,high.w2,bone,o2,o4,o8,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,o0,lm,o1,bone,q7,t3,av,cm,high.w2,high.eq,o2,o4,o8,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,f4,high.w2,lm,t4,o0,t5,y8,o5,bone,o4,o8,y,bzero,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,f4,la,high.w2,lm,high.eq,t4,o0,t5,y8,o5,bone,o4,o8,y,bzero,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,high.w2,f4,lm,t4,o0,t5,y8,o5,bone,o4,o8,y,bzero,q7]
