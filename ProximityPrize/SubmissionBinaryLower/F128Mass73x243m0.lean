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
theorem F128Mass73x243m0:RulesB72 .f 128 ⟨38475149855408861130834802772356391985664,38475149855408861130834802772356391985664,-57648528203821730748870388581050122363392,2145570048510138538276617503738624229804,29781528719159505959612996365202275015252,-31927098767669644497889613868940899245056,2145570048510138538276617503738624229804,0,32732686275745864894292150558021997239116,57648528203821730748870388581050122363392,1241133866303511649381767831366335225344,0,-22053029593978331385357912168511230951078,0,1453952213798712394217838743183326704582,0,541240691292782726949551906525930804425⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g5:=h.pay.pole.1;have g7:=h.pay.floor;have g8:=h.pay.pos;have g9:=h.q.he.1;have y1:=h.q.he.2;have y2:=h.q.hv.1;have y3:=h.q.hv.2;have y4:=h.q.hc;have y5:=h.q.hL;have y6:=h.q.hi;have y8:=h.q.hr;have y9:=h.q.ha;have o2:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y4,y6,g8,re,un,ezr,boost0,t0,l0,y0]
  ·rcases h.vCases with q4|⟨q4,q6,j4,j3,j5,f6⟩
   ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,q7,q5⟩|⟨q2,q8,q7,q5⟩|⟨q2,q8,q7,q5⟩|⟨q2,q8,q7,q5⟩|⟨q2,q8,q7,q5⟩
    ·linarith only[y4,y5,y3,o2,g8,re,ezr,erz,az,boost0,boost1,t0,y0,q8]
    ·linarith only[y4,y5,g9,o2,g8,g7,rb,ez,ezr,boost0,boost1,t0,y0,q8]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
     ·linarith only[q2,q3]
     ·linarith only[y4,y5,o2,g7,rb,ez,ezr,boost0,boost1,t0,y0,q4,q5,q3]
     ·linarith only[y4,y5,g9,y8,ut,erz,hz.hw,boost0,t0,y0,q2,q5,q3]
     ·linarith only[y4,y5,g9,y3,y8,o2,ut,erz,hz.hw,boost0,t0,y0,q2,q3]
     ·linarith only[y4,y5,g9,y3,o2,un,ezr,erz,boost0,t0,y0,q3,j0]
     ·linarith only[y4,y5,g9,y3,y8,ut,ezr,erz,boost0,t0,y0,q2,q7,q3]
     ·linarith only[y4,y5,g9,y3,y8,o2,ut,ezr,erz,boost0,t0,y0,q2,q3]
     ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q3]
    ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
     ·linarith only[g9,y2,y3,h.b0,h.so,erz,az,t0,q3]
     ·linarith only[y4,y5,y1,y6,y3,h.q.hs,o2,g5,um,boost1,t0,y0,q7,j0]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
      ·linarith only[q2,q1]
      ·linarith only[y4,y5,y9,o2,g8,ez,ezr,boost0,t0,y0,q4,q3,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,o2,g8,rb,ezr,boost0,boost1,t0,y0,q4,q3,q1,q0]
       ·linarith only[y4,y5,g9,y2,y8,ezr,erz,boost0,t0,y0,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q9]
       ·linarith only[y4,y5,g9,y8,ezr,erz,boost0,t0,y0,q4,q5,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,re,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q0]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,g9,y9,o2,ez,ezr,boost0,t0,y0,q4,q3,q0]
       ·linarith only[y4,y5,g9,y2,un,ezr,erz,boost0,t0,y0,j2,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q9]
       ·linarith only[y4,y5,g9,y8,ezr,erz,boost0,t0,y0,q4,q5,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·linarith only[y4,y5,g9,y3,y8,y9,ezr,erz,boost0,t0,y0,q5,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,g9,y2,o2,g5,g7,rb,ez,ezr,boost1,t0,y0,q0]
       ·linarith only[y4,y5,g9,y8,un,ezr,erz,boost0,t0,y0,q5,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,o2,un,ezr,boost0,t0,y0,q4,q0,q9]
       ·linarith only[y4,y5,g9,y3,y8,y9,ut,erz,boost0,t0,y0,q2,q7,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,y9,o2,g8,ezr,boost0,t0,y0,q4,q3,q1,q0]
       ·linarith only[y4,y5,g9,y3,y8,ezr,erz,boost0,t0,y0,q5,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,o2,un,ezr,boost0,t0,y0,q4,q0,q9]
       ·linarith only[y4,y5,y8,re,ut,erz,boost0,t0,y0,q4,q2,q5,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,hz.hw,boost0,t0,y0,q0]
    ·linarith only[y4,y5,g9,y2,ut,ez,ezr,erz,boost0,t0,y0,q2,q7,q5]
    ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
     ·linarith only[y4,y5,y2,y3,o2,re,ut,ez,boost0,boost1,t0,y0,q5,q3]
     ·linarith only[y4,y5,g9,y6,h.q.hs,o2,g5,um,ez,boost1,t0,y0,q7,j0]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
      ·linarith only[q2,q1]
      ·linarith only[y4,y5,y9,o2,g8,ez,ezr,boost0,t0,y0,q4,q3,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,o2,g8,rb,ezr,boost0,boost1,t0,y0,q4,q3,q1,q0]
       ·linarith only[y4,y5,g9,y2,re,ezr,erz,boost0,t0,y0,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q9]
       ·linarith only[y4,y5,g9,y3,y8,ut,ezr,erz,boost0,t0,y0,q2,q5,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,un,ezr,erz,boost0,t0,y0,q0]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,g9,y9,o2,ez,ezr,boost0,t0,y0,q4,q3,q0]
       ·linarith only[y4,y5,g9,y8,ezr,erz,boost0,t0,y0,q4,j2,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q9]
       ·linarith only[y4,y5,g9,y2,y3,un,ezr,erz,boost0,t0,y0,q5,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,re,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·linarith only[y4,y5,g9,y3,y8,ut,ezr,erz,boost0,t0,y0,q2,q5,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,g9,y2,o2,g5,g7,rb,ez,ezr,boost1,t0,y0,q0]
       ·linarith only[y4,y5,g9,y8,un,ezr,erz,boost0,t0,y0,q5,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q9]
       ·linarith only[y4,y5,g9,y2,y3,y8,ezr,erz,boost0,t0,y0,q5,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,y9,o2,g8,ezr,boost0,t0,y0,q4,q3,q1,q0]
       ·linarith only[y4,y5,g9,y3,y8,ezr,erz,boost0,t0,y0,q5,q1,q0]
       ·linarith only[y4,y5,g9,y2,o2,ut,ez,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,o2,un,ezr,boost0,t0,y0,q4,q0,q9]
       ·linarith only[y4,y5,g9,y2,y3,y8,ezr,erz,boost0,t0,y0,q5,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,un,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,hz.hw,boost0,t0,y0,q0]
    ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
     ·linarith only[y4,y5,y1,y2,y3,o2,ut,boost0,boost1,t0,y0,q7,q5,q3]
     ·linarith only[y4,y5,y3,o2,re,ut,av,erz,boost0,boost1,t0,y0,q5,j0]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
      ·linarith only[q2,q1]
      ·linarith only[y4,y5,y9,o2,g8,ez,ezr,boost0,t0,y0,q4,q3,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,o2,g8,rb,ezr,boost0,boost1,t0,y0,q4,q3,q1,q0]
       ·linarith only[y4,y5,g9,y2,y8,ezr,erz,boost0,t0,y0,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,un,ezr,erz,boost0,t0,y0,q9]
       ·linarith only[y4,y5,g9,y2,y3,ut,ezr,erz,boost0,t0,y0,q2,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,re,ezr,erz,boost0,t0,y0,q0]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,y1,y2,y3,o2,rb,ezr,boost0,boost1,t0,y0,q3,q0]
       ·linarith only[y4,y5,g9,y8,un,ezr,erz,boost0,t0,y0,j2,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,o2,un,ezr,boost0,t0,y0,q4,q0,q9]
       ·linarith only[y4,y5,g9,y3,y8,ezr,erz,boost0,t0,y0,q5,q1,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,hz.hw,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,boost0,t0,y0,q1,q0]
      ·linarith only[y4,y5,g9,y3,y8,ezr,erz,hz.hw,boost0,t0,y0,q5,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,y1,y6,y3,y8,o2,ezr,boost0,t0,y0,q3,q0]
       ·linarith only[y4,y5,g9,y8,un,ezr,erz,boost0,t0,y0,q5,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y3,o2,un,ezr,erz,boost0,t0,y0,q0,q9]
       ·linarith only[y4,y5,g9,y2,y3,y8,ezr,erz,boost0,t0,y0,q5,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,hz.hw,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,boost0,t0,y0,q5,q0]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q9⟩|q0|q0|q0
       ·linarith only[q2,q0]
       ·linarith only[y4,y5,y9,o2,g8,ezr,boost0,t0,y0,q4,q3,q1,q0]
       ·linarith only[y4,y5,g9,y3,y8,ezr,erz,boost0,t0,y0,q5,q1,q0]
       ·linarith only[y4,y5,g9,y2,y3,o2,ut,ezr,erz,boost0,t0,y0,q2,q0]
       ·linarith only[y4,y5,g9,y3,o2,un,ezr,erz,boost0,t0,y0,q0,q9]
       ·linarith only[y4,y5,g9,y3,y8,ut,ezr,erz,boost0,t0,y0,q2,q5,q0]
       ·linarith only[y4,y5,g9,y2,y3,y8,o2,ezr,erz,boost0,t0,y0,q0]
       ·linarith only[y4,y5,g9,y3,y8,o2,ezr,erz,boost0,t0,y0,q5,q0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
    rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,q7,q5⟩|⟨q2,q8,q7,q5⟩|⟨q2,q8,q7,q5⟩|⟨q2,q8,q7,q5⟩|⟨q2,q8,q7,q5⟩
    ·linarith only[y4,y5,o2,g8,re,un,av,erz,boost0,boost1,t0,y0,vw,q8]
    ·linarith only[y4,y5,y3,o2,g8,re,rb,ezr,boost0,boost1,t0,y0,q6,q8]
    ·linarith only[y4,y5,g9,ezr,erz,az,boost0,t0,y0,q6,vr,q5]
    ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
     ·linarith only[y4,y5,y3,av,ez,boost0,t0,y0,q6,vr,q7,q5,q3]
     ·linarith only[y4,y5,y6,y3,o2,g5,re,um,boost1,t0,y0,q6,q7,j0]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
      ·linarith only[j5,q1]
      ·linarith only[y4,y5,g9,o2,g8,rb,ez,ezr,boost0,boost1,t0,y0,q3,q1]
      ·linarith only[y4,y5,g9,av,rb,erz,boost0,boost1,t0,y0,q6,vr,q5,q1]
      ·linarith only[y4,y5,g9,y3,ezr,erz,boost0,t0,y0,q6,vr,q3,j2]
      ·linarith only[y4,y5,g9,g8,ezr,erz,boost0,t0,y0,q6,vr,q5,q1]
      ·linarith only[y4,y5,g9,y3,ezr,erz,boost0,t0,y0,q6,vr,q5,q1]
      ·linarith only[y4,y5,g9,g8,ezr,erz,boost0,t0,y0,q6,vr,q5,q1]
    ·linarith only[y4,y5,y3,ezr,erz,boost0,t0,y0,q6,ve,vr,q7,q5]
    ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
     ·linarith only[y4,y5,g9,av,rb,ez,boost0,boost1,t0,y0,q6,vr,q5,q3]
     ·linarith only[y4,y5,g9,y6,o2,g5,um,ez,boost1,t0,y0,q6,q7,j0]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
      ·linarith only[j5,q1]
      ·linarith only[y4,y5,g9,o2,rb,ez,ezr,boost0,boost1,t0,y0,q5,q3,q1]
      ·linarith only[y4,y5,g9,av,rb,erz,boost0,boost1,t0,y0,q6,vr,q5,q1]
      ·linarith only[y4,y5,g9,y3,ezr,erz,boost0,t0,y0,q6,vr,q3,j2]
      ·linarith only[y4,y5,g9,g8,ezr,erz,boost0,t0,y0,q6,vr,q5,q1]
      ·linarith only[y4,y5,g9,y3,av,ezr,erz,boost0,t0,y0,q6,vr,q1]
      ·linarith only[y4,y5,g9,g8,ezr,erz,boost0,t0,y0,q6,vr,q5,q1]
    ·rcases h.noGPay with q3|⟨q3,j0⟩|q3
     ·linarith only[y4,y5,g9,av,rb,ez,boost0,boost1,t0,y0,q6,vr,q5,q3]
     ·linarith only[y4,y5,y3,o2,re,av,erz,boost0,boost1,t0,y0,q6,q7,j0]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
      ·linarith only[j5,q1]
      ·linarith only[y4,y5,g9,o2,g8,rb,ez,ezr,boost0,boost1,t0,y0,q3,q1]
      ·linarith only[y4,y5,g9,av,rb,erz,boost0,boost1,t0,y0,q6,vr,q5,q1]
      ·linarith only[y4,y5,g9,y3,rb,ezr,erz,boost0,boost1,t0,y0,q6,vr,j2]
      ·linarith only[y4,y5,g9,g8,ezr,erz,boost0,t0,y0,q6,vr,q5,q1]
      ·linarith only[y4,y5,g9,y3,ezr,erz,boost0,t0,y0,q6,vr,q5,q1]
      ·linarith only[y4,y5,g9,y3,av,ezr,erz,boost0,t0,y0,q6,vr,q1]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q4|⟨q4,q6,j4⟩
   ·rcases h.neg hz with q2|⟨q2,q8⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·linarith only[y4,y5,y1,g8,ut,ez,kwz,boost0,tf,y0,q4,q3]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
      ·linarith only[y4,y5,y1,h.b0,h.so,g8,ut,ez,kwz,boost0,boost1,y0,q2,q1]
      ·rcases h.vCases with q0|⟨q0,q9,f7,f2,f8,f9⟩
       ·linarith only[y4,y5,y6,g8,ut,boost0,y0,q4,q3,q1,q0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
        linarith only[y4,y5,h.b0,h.so,g8,g7,av,boost0,tf,y0,q2,q9,f2,ve]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·linarith only[y4,y5,y1,g8,ut,ez,kwz,boost0,tf,y0,q4,q3]
     ·rcases h.vCases with q1|⟨q1,j2,g0,g1,g2,g3⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
       ·linarith only[y4,y5,y1,y9,h.b0,h.so,g8,g7,uv,ez,kwz,boost0,y0,q0]
       ·linarith only[y4,y5,y6,g8,ut,boost0,y0,q4,q3,q1,q0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
       rcases splitGap53 h.q.hp (by decide) (16) with q0|q0
       ·linarith only[tf,q8,q1,ve,q0]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with f0|f0
        ·linarith only[y4,y5,y3,h.b0,h.so,g8,g7,av,boost0,y0,q8,j2,ve,f0]
        ·linarith only[y4,y5,y6,y3,g8,av,boost0,y0,j2,q0,f0]
   ·rcases h.uCases with q2|⟨q2,q8,q7,q5,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·linarith only[y2,ez,kwz,tf,q3]
     ·rcases h.neg hz with q1|⟨q1,j2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·linarith only[q4,q2,q0]
       ·linarith only[y4,y5,y1,h.b0,h.so,g8,un,av,ez,boost1,y0,j4,q3,q1,q0]
      ·linarith only[y4,y5,g8,av,ez,kwz,boost0,boost1,y0,q6,j4,q2,q3,q1]
    ·rcases h.cash67 with q3|⟨q3,j0⟩
     ·linarith only[ut,q2,q3]
     ·linarith only[y4,y5,y1,uv,uk,kwz,boost0,boost1,tf,y0,j4,q2,q7,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.floor;have g8:=h.pay.pos;have y4:=h.q.hc;have y5:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j7⟩|⟨j6,j7⟩
  ·rcases hf with q4|q4
   ·rcases more (by omega) with q2|q2
    ·linarith only[y4,y5,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,g7,av,hg,ie,boost0,j6,j7,q2]
    ·linarith only[y4,y5,h.q.he.1,h.q.ha,h.b0,h.so,g8,g7,uv,hg,ie,boost0,j6,j7,q2]
   ·rcases more (by omega) with q2|q2
    ·linarith only[y4,y5,h.q.he.1,h.q.ha,h.b0,h.so,g8,g7,av,hg,ie,boost0,j6,j7,q2]
    ·linarith only[y4,y5,h.q.he.1,h.q.ha,h.b0,h.so,g8,g7,uv,hg,ie,boost0,j6,j7,q2]
  ·linarith only[y4,y5,h.q.hi,g8,uv,hg,ie,gr,boost0,j6,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.floor;have g8:=h.pay.pos;have g9:=h.q.he.1;have y4:=h.q.hc;have y9:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j1|j1
  ·specialize eqn j1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q4|q4
    ·linarith only[y4,g9,y9,h.b0,h.so,g8,g7,av,hg,ie,hs,hL,boost0,wax0,wax1,q4]
    ·linarith only[y4,g9,y9,h.b0,h.so,g8,g7,uv,hg,hk,rv,boost0,lmu,wax0,wax1,q4]
   ·rcases nu with q4|q4
    ·linarith only[y4,y9,h.q.hs,h.b0,h.so,g8,g7,av,hg,ie,hs,boost0,wax0,wax1,wax3,q4]
    ·linarith only[y4,g9,y9,h.b0,h.so,g8,g7,uv,hg,hk,rv,boost0,wax0,wax1,wax3,q4]
   ·rcases nu with q4|q4
    ·linarith only[y4,y9,h.q.hs,h.b0,h.so,g8,g7,av,hg,ie,hs,boost0,lmu,wax0,wax3,q4]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·linarith only[y4,h.q.he.2,g8,uv,hg,ie,hk,boost0,lmu,wax0,wax3,q4,q2]
     ·rcases h.fix with q3|⟨q3,j0,j9⟩
      ·linarith only[y4,h.q.hi,g8,ut,cm,ie,hk,boost0,wax1,wax3,q2,q3]
      ·rcases step53 k (21) with q1|q1
       ·linarith only[y4,h.q.hv.1,h.b0,h.so,g8,ut,ie,hk,boost0,boost1,lmu,wax0,wax3,q4,q2,q1]
       ·linarith only[y4,h.q.he.2,h.q.hi,h.b0,h.so,uv,av,ie,hk,boost0,boost1,lmu,wax0,wax3,q4,j9,q1]
   ·linarith only[y4,h.q.hi,g8,ur,cm,ie,hk,rv,boost0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q4|q4
   ·linarith only[g9,h.q.hv.1,h.q.hv.2,y9,h.q.hK,g7,av,cm,hs,rv,boost0,lmu,j1,y,q4]
   ·linarith only[g9,h.q.hs,h.limit,g8,g7,uv,av,cm,hk,rv,boost0,lmu,j1,y,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.floor;have g8:=h.pay.pos;have g9:=h.q.he.1;have y4:=h.q.hc;have y5:=h.q.hL;have y6:=h.q.hi;have y9:=h.q.ha;have o5:=h.b0;have o6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,j8⟩|⟨j1,j8⟩|⟨j1,j8⟩
  ·specialize one j1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y4,g9,o5,o6,g8,av,hg,la,hw,high.eq,high.w2,boost0,wax0,wax1,wax3]
   ·linarith only[y4,y5,g9,o5,o6,g8,av,hg,la,hw,high.eq,high.w2,boost0,wax0,wax2]
   ·linarith only[y4,g9,o5,o6,g8,av,hg,la,hw,high.eq,high.w2,boost0,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q4|q4
    ·linarith only[y4,y5,h.q.hv.1,y9,o5,o6,g8,av,hg,la,high.eq,boost0,wax0,wax1,q4]
    ·rcases h.uCases with q2|⟨q2,q8,q7,q5,f1⟩
     ·linarith only[y4,y5,y6,g8,cm,ie,boost0,wax0,wax1,q4,q2]
     ·linarith only[y4,y5,g9,y6,o5,o6,g8,uv,hg,ie,high.eq,boost0,wax0,wax1,q7]
   ·linarith only[y4,g9,o5,g8,g7,av,hg,ie,la,lb,high.eq,boost0,boost1,wax0,wax1,wax3]
   ·rcases step53 r (89) with q4|q4
    ·linarith only[y4,y5,h.q.hv.1,y9,o5,o6,g8,av,hg,ie,high.eq,boost0,wax0,wax2,q4]
    ·rcases h.vCases with q2|⟨q2,q8,q7,q5,f1,f3⟩
     ·rcases h.uCases with q3|⟨q3,j0,j9,f4,f5⟩
      ·linarith only[y4,y5,y6,g8,cm,ie,boost0,wax0,wax2,q4,q2,q3]
      ·linarith only[y4,y5,g9,y6,o5,o6,g8,av,hg,ie,high.eq,boost0,wax0,wax2,j9]
     ·linarith only[y4,y5,y6,o5,o6,g8,un,av,hg,ie,high.eq,boost0,wax0,wax2,q2]
   ·rcases h.mains60 high with ⟨q4,q6⟩|⟨q4,q6,j4,j3⟩|⟨q4,q6,j4,j3⟩|⟨q4,q6,j4,j3,j5⟩|⟨q4,q6,j4,j3,j5⟩
    ·linarith only[g9,y9,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,j1,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
     ·rcases step53 p (373) with q3|q3
      ·linarith only[h.q.he.2,y9,av,cm,ie,high.eq,boost0,wax0,wax1,wax2,q6,j3,q2,q3]
      ·linarith only[y4,h.q.he.2,h.q.hv.2,un,av,hg,lm,boost0,wax0,wax1,wax2,q2,q3]
     ·rcases h.vCases with q3|⟨q3,j0,j9,f4,f5,g4⟩
      ·rcases step53 p (399) with q1|q1
       ·linarith only[ut,cm,ie,high.eq,boost0,j1,wax0,wax1,wax2,q4,q6,j3,q2,q3,q1]
       ·linarith only[y4,y6,ut,cm,ie,boost0,wax0,wax1,wax2,q4,q2,q1]
      ·linarith only[y6,av,cm,ie,high.eq,high.w2,boost0,j1,wax0,wax1,wax2,j3,q3,j0]
    ·rcases h.vCases with q2|⟨q2,q8,q7,q5,f1,f3⟩
     ·linarith only[y6,ut,av,cm,lm,high.eq,boost0,j1,wax0,wax1,wax2,q4,q6,j3,q2]
     ·linarith only[y6,av,cm,high.eq,high.w2,boost0,j1,wax0,wax1,wax2,j4,j3,q2,q8]
    ·linarith only[g9,av,cm,ie,lm,high.w2,high.w5,boost0,j1,wax0,wax1,wax2,j3,j5]
    ·linarith only[g9,av,cm,ie,lm,high.w2,high.w5,boost0,j1,wax0,wax1,wax2,j3,j5]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y4,y5,g9,y9,g7,av,cm,ie,high.eq,high.w2,high.w5,boost0,wax0,y7]
    ·linarith only[y4,y5,g9,y9,g7,av,cm,ie,lm,high.w2,high.w5,boost0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y5,g9,o5,o6,g8,g7,av,lb,hw,high.eq,high.w2,boost0,boost1,j1,j8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y5,g9,o5,o6,g8,g7,av,lb,hw,high.eq,high.w2,boost0,boost1,j1,j8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y5,g9,o5,o6,g8,g7,av,cm,lb,hw,high.eq,high.w2,boost0,boost1,j8,y]
