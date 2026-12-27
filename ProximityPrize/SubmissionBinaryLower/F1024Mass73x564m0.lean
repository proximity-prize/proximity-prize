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
theorem F1024Mass73x564m0:RulesB72 .f 1024 ⟨272218058917230982862514739116315907676160,272218058917230982862514739116315907676160,-327029863493415976843987756374584726268224,61193543257183826971640592738749799370640,204465211782020678415326941542653178549360,-265658755039204505386967534281402977920000,-20216775655857930343848602222138220873840,0,42376503642227988130457248348580217504905,0,6205161478385053665571666396104026818560,0,-137973437173990791249666067464409423892270,0,10873269496294901594581508791242864834230,6222483422199444692324683056992417925350,2527096964073761693145532770948690359310⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o3:=h.q.hr;have o4:=h.q.ha;have o5:=h.q.hX;have o6:=h.oddLimit;have o7:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o0,o2,y4,re,ue,ezr,erz,boost0,t0,l0,x0,y0]
  ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,q9,q4⟩|⟨q2,j0,q9,q4⟩|⟨q2,j0,q9,q4⟩|⟨q2,j0,q9,q4⟩|⟨q2,j0,q9,q4⟩
   ·linarith only[o0,o1,o5,y5,o4,o7,y4,ez,ezr,az,boost0,boost1,t0,y0,j0]
   ·linarith only[o0,o1,o5,y6,o7,y4,y3,rb,ez,ezr,boost0,boost1,t0,y0,j0]
   ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j1⟩|q3|q3|q3
    ·linarith only[q2,q3]
    ·linarith only[o0,o1,o5,y6,o7,y4,y3,ezr,erz,boost0,t0,y0,q4,q3]
    ·linarith only[o0,o1,o5,y5,y8,y9,re,ut,erz,boost0,t0,y0,q2,q4,q3]
    ·linarith only[o0,o1,o5,y5,y8,y9,o3,o7,ut,erz,boost0,t0,y0,q2,q3]
    ·linarith only[o0,o1,o5,y5,o3,o7,ut,ez,ezr,erz,boost0,t0,y0,q2,j1]
    ·linarith only[o0,o1,o5,y5,y9,o3,ut,erz,hz.hw,boost0,t0,y0,q2,q9,q3]
    ·linarith only[o0,o1,o5,y5,y8,y9,o3,o7,ezr,erz,boost0,t0,y0,q3]
    ·linarith only[o0,o1,o5,y9,o3,o7,re,ezr,erz,hz.hw,boost0,t0,y0,q3]
   ·rcases h.zero66 with q3|q3|q3|q3
    ·linarith only[q2,q3]
    ·linarith only[o0,o1,o5,y6,y8,y9,o7,y3,rb,ezr,boost0,boost1,t0,y0,q3]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q2,q1]
     ·linarith only[o0,o1,o5,y9,o7,y4,y3,rb,ezr,boost0,boost1,t0,y0,q3,q1]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,o4,o7,y4,rb,ezr,erz,boost0,boost1,t0,y0,q1,q0]
      ·linarith only[o0,o1,o5,y5,o3,ut,erz,hz.hw,boost0,t0,y0,q2,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,o3,o7,ut,ez,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y5,y8,o7,re,ezr,erz,boost0,t0,y0,q0,q7]
      ·linarith only[o0,o1,o5,o3,ut,av,ez,erz,boost0,t0,y0,q2,q4,q1,q0]
      ·linarith only[o0,o1,o5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q4,q0]
      ·linarith only[o0,o1,o5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q4,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,o4,o7,y4,ezr,erz,boost0,t0,y0,q3,q8,q0]
      ·linarith only[o0,o1,o5,y5,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q8,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y5,y9,o7,re,ut,ezr,erz,boost0,t0,y0,q2,q7]
      ·linarith only[o0,o1,o5,y9,o6,yn,ezr,erz,hz.hw,boost0,t0,y0,q9,q4,q0]
      ·linarith only[o0,o1,o5,y5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ut,erz,boost0,t0,y0,q2,q1,q0]
     ·linarith only[o0,o1,o5,o3,ut,av,ez,erz,boost0,t0,y0,q2,q9,q4,q1]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,o4,o7,y4,ezr,erz,boost0,t0,y0,q3,q1,q0]
      ·linarith only[o0,o1,o5,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y8,o3,o7,re,ezr,erz,boost0,t0,y0,q0,q7]
      ·linarith only[o0,o1,o5,o3,ut,av,ez,erz,boost0,t0,y0,q2,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,o4,o7,y4,ezr,erz,boost0,t0,y0,q3,q1,q0]
      ·linarith only[o0,o1,o5,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y8,o3,o7,un,ezr,erz,boost0,t0,y0,q0,q7]
      ·linarith only[o0,o1,o5,y5,y8,y9,o3,ezr,erz,boost0,t0,y0,q4,q0]
      ·linarith only[o0,o1,o5,y5,y8,o3,o7,ez,ezr,erz,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q0]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q2,q1]
     ·linarith only[o0,o1,o5,y6,o4,y4,rb,ezr,erz,boost0,boost1,t0,y0,q3,q1]
     ·linarith only[o0,o1,o5,o6,re,ut,av,yn,erz,boost0,t0,y0,q2,q4,q3,q1]
     ·linarith only[o0,o1,o5,o4,o6,ue,yn,ezr,erz,boost0,t0,y0,q3,q1,q8]
     ·linarith only[o0,o1,o5,o4,ezr,erz,az,boost0,t0,y0,q9,q4,q3,q1]
     ·linarith only[o0,o1,o5,av,ue,ezr,erz,boost0,t0,y0,q9,q4,q3,q1]
     ·linarith only[o0,o1,o5,o6,re,ut,av,yn,erz,boost0,t0,y0,q2,q9,q3,q1]
   ·linarith only[o0,o1,o5,y5,re,ut,ez,erz,hz.hw,boost0,t0,y0,q2,q9,q4]
   ·rcases h.noGPay with q3|⟨q3,j1⟩|q3
    ·linarith only[o0,o1,o5,y5,o4,o7,ut,rb,ez,boost0,boost1,t0,y0,q4,q3]
    ·linarith only[o0,o1,o5,y6,o7,y4,re,ezr,erz,boost0,boost1,t0,y0,q4,j1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q2,q1]
     ·linarith only[o0,o1,o5,y6,y9,o7,re,ezr,erz,boost0,t0,y0,q3,q1]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,o4,o7,y4,rb,ezr,erz,boost0,boost1,t0,y0,q1,q0]
      ·linarith only[o0,o1,o5,y5,o3,ezr,erz,hz.hw,boost0,t0,y0,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y8,y9,o3,o7,ezr,erz,boost0,t0,y0,q0,q7]
      ·linarith only[o0,o1,o5,y5,y9,o3,ezr,erz,hz.hw,boost0,t0,y0,q4,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,y6,y8,y9,o7,rb,ezr,boost0,boost1,t0,y0,q3,q0]
      ·linarith only[o0,o1,o5,y5,re,ezr,erz,hz.hw,boost0,t0,y0,q1,q8,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y8,o3,o7,re,ezr,erz,boost0,t0,y0,q0,q7]
      ·linarith only[o0,o1,o5,y5,y9,o3,ut,erz,boost0,t0,y0,q2,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,o3,o7,ez,ezr,erz,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o3,o7,ut,erz,boost0,t0,y0,q2,q0]
     ·linarith only[o0,o1,o5,y5,y9,o3,ezr,erz,hz.hw,boost0,t0,y0,q4,q1]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,y6,o2,y9,o7,re,ezr,boost0,t0,y0,q3,q0]
      ·linarith only[o0,o1,o5,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y5,y9,o7,re,ut,ezr,erz,boost0,t0,y0,q2,q7]
      ·linarith only[o0,o1,o5,y5,y9,o3,ezr,erz,hz.hw,boost0,t0,y0,q4,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ezr,erz,hz.hw,boost0,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,o7,y4,o6,yn,ez,ezr,erz,boost0,t0,y0,q1,q0]
      ·linarith only[o0,o1,o5,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y5,y9,o7,re,ut,ezr,erz,boost0,t0,y0,q2,q7]
      ·linarith only[o0,o1,o5,y5,y9,o3,ut,erz,hz.hw,boost0,t0,y0,q2,q4,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o3,o7,ezr,erz,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ezr,erz,hz.hw,boost0,t0,y0,q0]
   ·rcases h.noGPay with q3|⟨q3,j1⟩|q3
    ·linarith only[o0,o1,o5,y5,o7,ut,rb,ez,boost0,boost1,t0,y0,q9,q4,q3]
    ·linarith only[o0,o1,o5,y6,o7,re,ez,ezr,erz,boost0,boost1,t0,y0,q4,j1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q2,q1]
     ·linarith only[o0,o1,o5,y6,y9,o7,re,ezr,erz,boost0,t0,y0,q3,q1]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,o4,o7,y4,rb,ezr,erz,boost0,boost1,t0,y0,q1,q0]
      ·linarith only[o0,o1,o5,y5,o3,ezr,erz,hz.hw,boost0,t0,y0,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,o7,ut,ez,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o3,o7,ezr,erz,boost0,t0,y0,q7]
      ·linarith only[o0,o1,o5,y5,o3,ez,ezr,erz,hz.hw,boost0,t0,y0,q4,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,re,ezr,erz,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,y6,y8,y9,o7,rb,ezr,boost0,boost1,t0,y0,q3,q0]
      ·linarith only[o0,o1,o5,y5,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q8,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y8,o3,o7,re,ezr,erz,boost0,t0,y0,q0,q7]
      ·linarith only[o0,o1,o5,y5,y9,o3,ut,erz,boost0,t0,y0,q2,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,o3,o7,ez,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ut,erz,boost0,t0,y0,q2,q1,q0]
     ·linarith only[o0,o1,o5,y9,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q1]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,y6,o2,y9,o7,re,ezr,boost0,t0,y0,q3,q0]
      ·linarith only[o0,o1,o5,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,o7,ut,ez,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y5,y9,o7,re,ut,ezr,erz,boost0,t0,y0,q2,q7]
      ·linarith only[o0,o1,o5,y9,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ezr,erz,hz.hw,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ezr,erz,hz.hw,boost0,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q2,q0]
      ·linarith only[o0,o1,o5,o7,y4,o6,yn,ez,ezr,erz,boost0,t0,y0,q1,q0]
      ·linarith only[o0,o1,o5,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q1,q0]
      ·linarith only[o0,o1,o5,y5,y8,o7,ut,ez,ezr,erz,boost0,t0,y0,q2,q0]
      ·linarith only[o0,o1,o5,y5,y9,o7,re,ut,ezr,erz,boost0,t0,y0,q2,q7]
      ·linarith only[o0,o1,o5,y9,o3,re,ezr,erz,hz.hw,boost0,t0,y0,q4,q0]
      ·linarith only[o0,o1,o5,y5,y8,y9,o3,o7,ezr,erz,boost0,t0,y0,q0]
      ·linarith only[o0,o1,o5,y9,o3,o7,re,ezr,erz,hz.hw,boost0,t0,y0,q0]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with q2|⟨q2,j0,q9⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
    ·linarith only[o0,o1,o5,y6,y4,ut,uk,ez,kwz,boost0,tf,y0,q2,q3]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
     ·linarith only[o0,o1,o5,y6,h.b0,h.so,y4,uv,rb,ez,kwz,boost0,boost1,y0,q1]
     ·rcases h.neg hz with q0|⟨q0,q7⟩
      ·rcases h.vCases with q5|⟨q5,f2,f5,f1,f6,g0⟩
       ·rcases h.zeros60 with ⟨j2,j3⟩|⟨j2,j3⟩|⟨j2,j3,j5,j4⟩|⟨j2,j3,j5,j4⟩|⟨j2,j3,j5,j4⟩|⟨j2,j3,j5,j4⟩|⟨j2,j3,j5,j4⟩
        ·linarith only[q2,j2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f7|f7
         ·rcases step53 r (256) with j6|j6
          ·linarith only[o0,o1,o5,o2,h.b0,h.so,y4,ut,boost0,y0,q2,q3,q1,q5,j6]
          ·linarith only[o0,o1,o5,o2,y4,ut,ay,ez,boost0,y0,q2,q1,q5,j3,f7,j6]
         ·rcases step53 k (0) with j6|j6
          ·linarith only[o0,o1,o5,y5,o2,h.b0,h.so,y4,ut,boost0,y0,q2,q3,q1,j6]
          ·linarith only[o0,o1,o5,y6,o2,y4,ut,boost0,y0,q2,q3,q1,q5,j6]
        ·linarith only[o0,o1,o5,y6,h.b0,h.so,y4,y3,av,boost0,tf,y0,j3,j5,j4]
        ·linarith only[o0,o1,o5,y6,o2,y9,h.q.hK,av,boost0,tf,y0,j3,j5,j4]
        ·linarith only[o0,o1,o5,y6,o2,h.q.hs,y4,av,ez,boost0,tf,y0,j3,j5]
        ·linarith only[o0,o1,o5,y6,o2,y9,h.q.hs,y3,ut,boost0,boost1,y0,q3,j3,j4]
        ·linarith only[o0,o1,o5,y6,h.b0,h.so,y4,av,ez,boost0,tf,y0,j3,j5,j4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        linarith only[o0,o1,o5,h.b0,h.so,y4,y3,av,boost0,tf,y0,q0,f2,f1,ve]
      ·rcases h.vCases with q5|⟨q5,f2,f5,f1,f6,g0⟩
       ·linarith only[o0,o1,o5,o2,y4,ut,boost0,y0,q2,q3,q1,q0,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        linarith only[o0,o1,o5,o2,y4,ut,kz,boost0,tf,y0,q2,q7,q5,ve]
   ·rcases h.uCases with q3|⟨q3,j1,j7,f3,f4⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
     ·linarith only[y8,ez,kwz,tf,q1]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[q2,q3,q0]
      ·linarith only[o0,o1,o5,o2,h.b0,h.so,y4,un,av,ez,kwz,boost1,y0,q9,q1,q0]
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·linarith only[q2,q1]
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·linarith only[o0,o1,o5,y6,uk,ez,kwz,boost0,boost1,tf,y0,q3,j7,q8,q0]
      ·linarith only[o0,o1,o5,y6,uv,uk,boost0,boost1,tf,y0,q9,q3,j7,q8,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y6:=h.q.he.2;have o1:=h.q.hL;have o5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j9,j8⟩|⟨j9,j8⟩
  ·rcases hf with q2|q2
   ·rcases more (by omega) with q3|q3
    ·linarith only[h.q.hc,o1,o5,y6,h.q.ha,h.b0,h.so,y4,y3,av,hg,boost0,j9,j8,q2,q3]
    ·linarith only[h.q.hc,o1,o5,y6,h.q.hv.2,h.b0,h.so,y4,uv,hg,lf,boost0,boost1,j8,q2,q3]
   ·rcases more (by omega) with q3|q3
    ·linarith only[h.q.hc,o1,o5,y6,h.q.ha,h.q.hs,h.b0,h.so,y4,av,hg,lf,boost0,boost1,j9,j8,q3]
    ·linarith only[h.q.hc,o1,o5,y6,h.q.hv.2,h.b0,h.so,y4,y3,av,hg,boost0,j9,j8,q2,q3]
  ·linarith only[o1,o5,y6,h.b0,h.so,y4,y3,ut,uv,av,cm,gr,her,boost0,boost1,j9,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pos;have y6:=h.q.he.2;have y9:=h.q.hv.2;have o0:=h.q.hc;have o4:=h.q.ha;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o0,y6,o4,h.q.hs,t1,t2,y4,av,rb,hg,hs,boost0,boost1,lmu,xmu,wax0,wax1,q2]
    ·linarith only[o0,y6,h.q.hs,t1,t2,y4,uv,hg,hk,rv,boost0,lmu,xmu,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o0,y6,o4,h.q.hs,t1,t2,y4,av,rb,hg,hs,boost0,boost1,xmu,wax0,wax1,wax3,q2]
    ·linarith only[o0,y6,h.q.hs,t1,t2,y4,uv,hg,hk,rv,boost0,xmu,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o0,y6,o4,h.q.hs,t1,t2,y4,av,rb,hg,hs,boost0,boost1,lmu,xmu,wax0,wax3,q2]
    ·linarith only[o0,y6,y9,t1,t2,y4,uv,rb,hg,hk,boost0,boost1,lmu,xmu,wax0,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o0,y6,h.q.hi,y9,o4,t1,t2,y4,re,av,cm,hs,boost0,lmu,xmu,wax2,q2]
    ·rcases h.vCases with q3|⟨q3,j1,j7,f3,f4,g1⟩
     ·rcases nearDiv53 nuq with q1|⟨q1,q8⟩
      ·linarith only[y6,t1,t2,y4,ut,cm,rb,hk,rv,boost0,boost1,q6,wax0,wax1,wax2,q2,q1]
      ·rcases step53 k (0) with q0|q0
       ·rcases h.uCases with q5|⟨q5,f2,f5,f1,f6⟩
        ·linarith only[t1,t2,y4,re,ue,cm,hk,boost0,q6,wax0,wax1,wax2,q3,q0,q5]
        ·linarith only[y6,y9,y4,uk,cm,hk,boost0,q6,wax1,wax2,q3,q1,q0,f1]
       ·linarith only[y6,h.q.hi,y4,ue,cm,hk,boost0,q6,wax0,wax1,wax2,q3,q0]
     ·have vr:=hv q3
      rcases nearDiv53 nuq with q1|⟨q1,q8⟩
      ·linarith only[y6,h.q.hi,y9,h.q.hK,h.q.hs,y4,um,cm,boost0,q6,wax0,wax1,wax2,q2,q1]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
       ·linarith only[y6,vr,q0]
       ·linarith only[y6,y9,t1,t2,y4,h.pay.floor,av,cm,hk,boost0,q6,wax1,wax2,j1,q1,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[h.q.hL,y6,o4,h.q.hs,t1,t2,y4,av,cm,rb,hs,boost0,boost1,lmu,xmu,q6,y,q2]
   ·rcases nearDiv53 nuq with q3|⟨q3,j1⟩
    ·linarith only[y6,h.q.hs,t1,t2,y4,uv,cm,hk,rv,boost0,lmu,xmu,q6,y,q2,q3]
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·linarith only[q6,q1]
     ·linarith only[y6,h.q.hs,t1,t2,h.limit,y4,av,rb,hk,rv,boost0,boost1,xmu,q6,y,q3,j1,q8]
     ·rcases h.vCases with q0|⟨q0,q7,g5,g6,g7,g8⟩
      ·rcases step53 k (0) with q5|q5
       ·rcases h.uCases with j2|⟨j2,j3,j5,j4,g9⟩
        ·linarith only[t1,t2,y4,re,ue,hk,boost0,xmu,y,q3,j1,q1,q8,q0,q5,j2]
        ·linarith only[y6,y9,y4,uk,hk,boost0,xmu,y,q3,j1,q1,q8,q0,q5,j4]
       ·linarith only[y6,h.q.hi,y4,ue,hk,boost0,xmu,y,q3,j1,q1,q8,q0,q5]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·linarith only[y6,vr,q5]
       ·linarith only[y6,y9,t1,t2,y4,h.pay.floor,av,hk,boost0,xmu,y,q3,j1,q1,q8,q7,q5]
     ·linarith only[y6,h.q.hs,t1,t2,h.limit,y4,av,cm,rb,hk,rv,boost0,boost1,xmu,y,q3,j1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o4:=h.q.ha;have o5:=h.q.hX;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o0,y6,h.q.hs,t1,t2,y4,y3,av,hg,la,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[o0,o1,y6,h.q.hs,t1,t2,y4,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[o0,o5,y6,h.q.hs,t1,t2,y4,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[o0,o1,o5,y6,y8,y9,t1,t2,y4,av,hg,la,high.eq,boost0,wax0,wax1]
   ·linarith only[o0,y6,h.q.hs,t1,t2,y4,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (357) with q2|q2
    ·linarith only[y6,y8,y9,o4,t1,hg,la,high.eq,wax0,q2]
    ·rcases h.uCases with q3|⟨q3,j1,j7,f3,f4⟩
     ·rcases h.vCases with q1|⟨q1,q8,g2,f8,g3,g4⟩
      ·linarith only[o1,y6,o2,t1,y4,cm,la,high.eq,boost0,q6,wax0,wax1,wax2,q2,q3,q1]
      ·linarith only[o0,o1,y6,o2,t1,t2,y4,av,hg,high.eq,boost0,wax0,wax1,wax2,q8,f8]
     ·linarith only[o0,o1,y6,y8,t1,t2,y4,y3,av,hg,high.eq,boost0,wax0,wax1,wax2,j7]
   ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,q9,q4⟩|⟨q2,j0,q9,q4⟩|⟨q2,j0,q9,q4,f9⟩|⟨q2,j0,q9,q4,f9⟩
    ·linarith only[o5,y6,y9,o4,av,cm,lm,high.w2,high.w5,boost0,boost1,q6,wax0,wax1,wax2,j0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q3|q3
     ·linarith only[o5,y6,o4,av,cm,lm,high.w2,boost0,wax0,wax1,wax2,j0,q9,q4,q3]
     ·rcases h.vCases with q1|⟨q1,q8,g2,f8,g3,g4⟩
      ·rcases step53 a (0) with q0|q0
       ·rcases step53 k (853) with q5|q5
        ·rcases step53 r (682) with j2|j2
         ·linarith only[o0,o5,o4,av,lm,high.eq,high.w2,boost0,wax0,wax1,wax2,j0,q4,q3,j2]
         ·linarith only[high.eq,q6,wax0,q0,q5,j2]
        ·linarith only[o5,y6,o4,av,cm,high.eq,boost0,q6,wax0,wax1,wax2,q9,q4,q1,q5]
       ·rcases step53 p (3358) with q5|q5
        ·linarith only[o5,y8,y9,ut,cm,ie,high.eq,boost0,q6,wax0,wax1,wax2,q2,q9,q4,q5]
        ·rcases step53 k (853) with j2|j2
         ·linarith only[o5,ut,cm,high.eq,boost0,q6,wax0,wax1,wax2,q2,j0,q9,q1,q0,q5,j2]
         ·linarith only[o5,y6,o2,ut,cm,lm,boost0,q6,wax1,wax2,q2,q9,q4,q1,q0,j2]
      ·linarith only[o5,y6,y9,av,cm,high.eq,high.w2,boost0,q6,wax0,wax1,wax2,q4,q1,q8]
    ·rcases h.vCases with q3|⟨q3,j1,j7,f3,f4,g1⟩
     ·rcases step53 b (0) with q1|q1
      ·rcases step53 i (0) with q0|q0
       ·rcases step53 k (853) with q5|q5
        ·linarith only[lm,high.eq,high.w2,high.w5,q6,wax0,j0,q0,q5]
        ·linarith only[o0,o5,y6,o2,ut,av,cm,high.eq,boost0,wax0,wax1,wax2,q2,q4,q3,q5]
       ·linarith only[y6,y9,j0,q0]
      ·linarith only[y6,y9,h.bi,j0,q1]
     ·linarith only[y6,o2,high.w2,q9,q3,j1]
    ·linarith only[o5,y6,y8,o4,av,cm,ie,lm,high.w5,boost0,q6,wax0,wax1,wax2,q4]
    ·linarith only[o5,y6,o4,av,cm,ie,lm,high.w5,boost0,q6,wax0,wax1,wax2,q4,f9]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o1,o5,y6,t1,t2,y4,y3,av,cm,lm,high.w2,high.w5,boost0,q6,wax0,y7]
    ·linarith only[o1,o5,y6,t1,t2,y4,y3,av,cm,lm,high.w2,high.w5,boost0,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,h.q.hs,t1,y4,y3,av,la,lb,high.eq,high.w2,boost0,boost1,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,t1,y4,y3,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,h.q.hs,t1,y4,y3,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,f0,y]
