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
theorem G256Solo73x125a0n0:Rules53 .g 256 ⟨615407334101410982655693035520,615407334101410982655693035520,-1018536755694036415753963545600,271170907690022412608420184072,467989777792644424963418173944,-739160685482666837571838358016,-177881106282646314142259892216,0,483417301470452965487436526556,1478321370965333675143676716032,5366300649314266319516547072,7987769357312614808935549952,-250858883624396042863132292334,0,23708667917746600846433715252,1005145856438149363665035781,17000974931566132376266924887⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y1:=h.pay.floor;have y3:=h.q.he.1;have y5:=h.q.hv.1;have y6:=h.q.hv.2;have y8:=h.q.hc;have y9:=h.q.hL;have o1:=h.q.hr;have o3:=h.q.hX;have o5:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f1,g1⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·linarith only[q2,re,erz,ezr,y8,h.q.hi,h.pay.pos,g9,y5,q3,f1,g1]
  ·rcases h.noGPay with q6|⟨q6,q8⟩|q6
   ·linarith only[h.so,hz.hw,y3,az,q6,h.b0,y5,y6,q2]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q6,q1]
    ·linarith only[y1,re,o1,y6,ezr,y8,erz,q7,y5,av,y9,o3,q3,q2]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j5,j0⟩|⟨q1,q7,j5,j0⟩|⟨q1,q7,j5,j0⟩|⟨q1,q7,j5,j0⟩|⟨q1,q7,j5,j0⟩
    ·rcases h.cash67 with q4|⟨q4,j6⟩
     ·linarith only[q1,q4]
     ·linarith only[q6,y3,y6,av,y8,j6,erz,ezr,o1,y9,o3,q3,y5,q2]
    ·linarith only[q6,o5,ez,ezr,y6,y8,q7,g9,un,y9,o3,q3,h.q.hi,q2]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j6⟩|q4|q4|q4
     ·linarith only[q4,q1]
     ·linarith only[q4,q7]
     ·linarith only[j0,ezr,y5,erz,y8,hz.hw,g9,un,y9,o3,q3,q4,q2]
     ·linarith only[q4,erz,o5,y8,hz.hw,y6,y5,q1,ut,y9,o3,q3,o1,q2]
     ·linarith only[q4,erz,y5,y8,g9,o5,j6,ezr,un,y9,o3,q3,y3,q2]
     ·linarith only[q4,g9,y5,ezr,j5,y8,erz,y3,un,y9,o3,q3,y6,q2]
     ·linarith only[q4,y6,o5,erz,g9,y8,y3,ezr,un,y9,o3,q3,y5,q2]
     ·linarith only[q4,y6,ezr,o5,g9,y8,y3,erz,un,y9,o3,q3,y5,q2]
    ·rcases h.zero66 with q4|q4|q4|q4
     ·linarith only[q4,q1]
     ·linarith only[q7,q4]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q7,q0]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[o1,y5,erz,y8,ezr,q0,g9,y3,y9,o3,q3,q5,q2]
       ·linarith only[q5,erz,ez,o5,y8,y3,q1,y5,ut,y9,o3,q3,o1,q2]
       ·linarith only[q5,erz,j8,g9,y8,y3,o5,ezr,un,y9,o3,q3,y5,q2]
       ·linarith only[q5,g9,y5,j0,ezr,y8,erz,o1,re,y9,o3,q3,q2]
       ·linarith only[q5,y3,ez,o5,y8,erz,g9,ezr,un,y9,o3,q3,y5,q2]
       ·linarith only[q5,y3,o5,y6,y8,y5,erz,ezr,un,y9,o3,q3,g9,q2]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q5,q1]
       ·linarith only[q7,q5]
       ·linarith only[j1,re,o1,y8,ezr,erz,g9,y5,y9,o3,q3,q5,q2]
       ·linarith only[q5,y6,ut,o1,o5,y8,q1,erz,y3,y9,o3,q3,y5,q2]
       ·linarith only[o5,j8,q1,o1,y8,re,erz,y5,ut,y9,o3,q3,ez,q2]
       ·linarith only[q5,re,j0,y8,q1,erz,ezr,ut,y9,o3,q3,o1,q2]
       ·linarith only[q5,y6,o1,erz,y8,y5,o5,g9,ezr,re,y9,o3,q3,q2]
       ·linarith only[q5,erz,o5,re,y8,q1,y6,y5,ut,y9,o3,q3,o1,q2]
      ·linarith only[j0,q0,re,y8,q1,erz,ezr,ut,y9,o3,q3,o1,q2]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q5,q1]
       ·linarith only[q7,q5]
       ·linarith only[q0,o1,re,erz,y8,ezr,j0,g9,y5,y9,o3,q3,q5,q2]
       ·linarith only[y6,y3,y5,o1,erz,y8,q5,o5,ut,y9,o3,q3,q1,q2]
       ·linarith only[erz,re,q1,ez,y8,o5,j8,y5,ut,y9,o3,q3,o1,q2]
       ·linarith only[ezr,y5,j0,y8,erz,q5,g9,o1,re,y9,o3,q3,q2]
       ·linarith only[q5,erz,y6,y8,y5,o5,g9,ezr,re,y9,o3,q3,o1,q2]
       ·linarith only[q5,erz,o5,re,y8,q1,y6,y5,ut,y9,o3,q3,o1,q2]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q5,q1]
       ·linarith only[q7,q5]
       ·linarith only[q0,o1,j0,re,y8,ezr,erz,g9,y5,y9,o3,q3,q5,q2]
       ·linarith only[o1,y6,y3,o5,erz,y8,q5,y5,ut,y9,o3,q3,q1,q2]
       ·linarith only[y5,erz,ez,y8,g9,y3,ezr,j8,un,y9,o3,q3,o5,q2]
       ·linarith only[erz,q5,j0,ezr,re,y8,o1,q1,ut,y9,o3,q3,q2]
       ·linarith only[y5,erz,ezr,ez,y8,g9,y3,q5,un,y9,o3,q3,o5,q2]
       ·linarith only[q5,erz,o5,re,y8,q1,y6,y5,ut,y9,o3,q3,o1,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q7,q0]
      ·linarith only[h.q.hi,erz,o1,y5,j5,y8,q4,q0,q1,ut,y9,o3,q3,q2]
      ·linarith only[g9,j1,q4,y5,o1,y8,ezr,re,y9,o3,q3,erz,q2]
      ·linarith only[j0,q0,y5,y8,g9,y3,ezr,re,y9,o3,q3,erz,q2]
      ·linarith only[q0,q4,ezr,y5,y8,j0,y3,g9,re,y9,o3,q3,erz,q2]
      ·linarith only[q0,q4,g9,j5,y5,y8,o1,ezr,re,y9,o3,q3,erz,q2]
    ·linarith only[j0,q1,ez,re,erz,y8,j5,y5,y3,ut,y9,o3,q3,q2]
    ·rcases h.zero67 with q4|q4|q4|⟨q4,j6⟩|q4|q4|q4
     ·linarith only[q4,q1]
     ·linarith only[q4,q7]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q0,q7]
      ·linarith only[o1,y5,ezr,y8,hz.hw,q4,erz,ut,y9,o3,q3,q0,q2]
      ·linarith only[o5,q0,ez,erz,y8,y5,o1,q1,ut,y9,o3,q3,y3,q2]
      ·linarith only[ezr,j1,o5,y5,y8,erz,y3,g9,un,y9,o3,q3,y6,q2]
      ·linarith only[j0,q0,y3,y6,g9,y8,y5,ezr,re,y9,o3,q3,erz,q2]
      ·linarith only[q0,y5,ez,o5,erz,y8,y3,ezr,re,y9,o3,q3,g9,q2]
      ·linarith only[q0,y5,ez,o5,erz,y8,y3,ezr,re,y9,o3,q3,g9,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q7,q0]
      ·linarith only[j6,erz,re,y8,o1,ezr,g9,y5,y9,o3,q3,q0,q2]
      ·linarith only[y6,ezr,erz,o5,y3,y8,ut,q0,o1,y5,y9,o3,q3,q2]
      ·linarith only[j1,erz,o5,re,y8,o1,ezr,g9,y5,y9,o3,q3,y6,q2]
      ·linarith only[j0,q0,y5,o1,y8,erz,y6,q1,ut,y9,o3,q3,re,q2]
      ·linarith only[ezr,o5,y5,erz,y3,y8,y6,q0,g9,un,y9,o3,q3,q2]
      ·linarith only[q0,o5,o1,y5,y8,erz,y6,q1,ut,y9,o3,q3,re,q2]
     ·linarith only[j0,q4,y5,y6,y8,erz,o1,re,q1,ut,y9,o3,q3,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q7,q0]
      ·linarith only[q4,o1,re,erz,y8,ezr,j0,g9,y5,y9,o3,q3,q0,q2]
      ·linarith only[o1,y6,y3,o5,erz,y8,q0,y5,ut,y9,o3,q3,q1,q2]
      ·linarith only[ezr,o5,erz,j1,re,y8,o1,g9,y5,y9,o3,q3,y6,q2]
      ·linarith only[o1,re,q0,y5,y8,erz,j0,q1,ut,y9,o3,q3,y6,q2]
      ·linarith only[q0,y6,y5,o1,y8,erz,o5,re,q1,ut,y9,o3,q3,q2]
      ·linarith only[q0,y6,o5,y5,y8,erz,o1,re,q1,ut,y9,o3,q3,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q0,q7]
      ·linarith only[q4,o1,re,ezr,y8,j0,erz,g9,y5,y9,o3,q3,q0,q2]
      ·linarith only[o1,y6,y3,o5,erz,y8,q0,y5,ut,y9,o3,q3,q1,q2]
      ·linarith only[y3,re,ez,y5,y8,erz,j1,q1,ut,y9,o3,q3,o5,q2]
      ·linarith only[ezr,q0,y3,y5,y8,j0,y6,o1,ut,y9,o3,q3,erz,q2]
      ·linarith only[erz,y3,y5,q0,y8,o5,y6,g9,un,y9,o3,q3,ezr,q2]
      ·linarith only[q0,y6,o5,y5,y8,erz,o1,re,q1,ut,y9,o3,q3,q2]
    ·rcases h.zero67 with q4|q4|q4|⟨q4,j6⟩|q4|q4|q4
     ·linarith only[q4,q1]
     ·linarith only[q4,q7]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q0,q7]
      ·linarith only[o1,y5,ezr,y8,hz.hw,q4,ut,erz,y9,o3,q3,q0,q2]
      ·linarith only[o5,q0,ez,erz,y8,y5,o1,q1,ut,y9,o3,q3,y3,q2]
      ·linarith only[y6,j1,o5,y8,y5,y3,ezr,g9,un,y9,o3,q3,erz,q2]
      ·linarith only[j0,q0,ez,erz,y5,y8,y3,g9,re,y9,o3,q3,ezr,q2]
      ·linarith only[q0,y5,o5,g9,y8,ez,y3,ezr,re,y9,o3,q3,erz,q2]
      ·linarith only[q0,y5,ez,o5,g9,y8,y3,ezr,re,y9,o3,q3,erz,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q7,q0]
      ·linarith only[j6,re,o1,y8,ezr,erz,g9,y5,y9,o3,q3,q0,q2]
      ·linarith only[o5,y6,o1,ut,y8,y5,q0,q1,erz,y9,o3,q3,hz.hw,q2]
      ·linarith only[j1,re,o5,o1,y8,ezr,erz,g9,y5,y9,o3,q3,y6,q2]
      ·linarith only[j0,y5,o1,y8,erz,y6,q0,q1,ut,y9,o3,q3,re,q2]
      ·linarith only[y5,erz,re,o1,y8,ez,o5,q0,q1,ut,y9,o3,q3,q2]
      ·linarith only[q0,erz,y5,o1,y8,o5,y6,q1,ut,y9,o3,q3,re,q2]
     ·linarith only[j0,q4,re,y6,y8,erz,o1,q1,ut,y9,o3,q3,y5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q7,q0]
      ·linarith only[q4,erz,re,o1,y8,ezr,j0,g9,y5,y9,o3,q3,q0,q2]
      ·linarith only[o1,y6,o5,q1,y8,y3,q0,y5,ut,y9,o3,q3,erz,q2]
      ·linarith only[erz,j1,re,o5,o1,y8,ezr,g9,y5,y9,o3,q3,y6,q2]
      ·linarith only[y6,q0,re,o1,erz,y8,j0,q1,ut,y9,o3,q3,y5,q2]
      ·linarith only[q0,o1,re,y6,y8,erz,o5,q1,ut,y9,o3,q3,y5,q2]
      ·linarith only[q0,erz,re,o1,y8,o5,y6,q1,ut,y9,o3,q3,y5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q0,q7]
      ·linarith only[q4,ezr,re,o1,y8,j0,erz,g9,y5,y9,o3,q3,q0,q2]
      ·linarith only[o1,y6,y3,o5,y8,erz,q0,y5,ut,y9,o3,q3,q1,q2]
      ·linarith only[y3,y5,re,ez,y8,o5,j1,q1,ut,y9,o3,q3,erz,q2]
      ·linarith only[y6,erz,re,q0,y8,j0,o1,q1,ut,y9,o3,q3,y5,q2]
      ·linarith only[y3,erz,q0,ez,y8,o5,y5,g9,un,y9,o3,q3,ezr,q2]
      ·linarith only[q0,erz,y5,y6,y8,o5,o1,q1,ut,y9,o3,q3,re,q2]
  ·rcases h.noGPay with q6|⟨q6,q8⟩|q6
   ·linarith only[h.so,hz.hw,az,q6,h.b0,y5,y6,y3,q2]
   ·linarith only[q8,h.q.ha,y5,re,o1,y8,erz,y6,y1,ezr,y9,o3,q3,q2]
   ·linarith only[q6,o1,ez,az,hz.hw,y8,erz,y5,ut,y9,o3,q3,ezr,q2]
  ·linarith only[rb,hz.hw,o1,az,y1,y8,erz,y5,ezr,y9,o3,q3,ez,q2]
  ·linarith only[h.q.he.2,ez,kwz,y8,h.q.hi,uk,h.pay.pos,ut,y9,o3,q3,kz,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.floor;have y2:=h.pay.pos;have y3:=h.q.he.1;have y5:=h.q.hv.1;have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o3:=h.q.hX;have o8:=h.b0;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f1⟩|⟨q2,q3,f1⟩|⟨q2,q3⟩
  ·rcases h.fix with q6|⟨q6,q8,j4⟩
   ·rcases hf with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (255) with q4|q4
     ·linarith only[q6,q1,y5,y1,q4,y8,av,h.q.hv.2,lf,h.q.hK,ut,y9,o3,q3,hg]
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q0|q0
      ·linarith only[cm,q4,uk,h.q.hK,ie,y8,o0,lf,uv,q6,y9,o3,q3,q0]
      ·linarith only[av,cm,q6,ie,y8,y1,o0,q0,h.q.hK,ut,y9,o3,q3,q4]
    ·linarith only[q2,q1,ie,o9,h.q.ha,y8,o8,y3,y5,y2,av,ut,y9,o3,q3,hg]
   ·rcases hf with q1|q1
    ·linarith only[ie,q1,j4,h.q.hK,q8,y1,y8,y3,y2,h.q.ha,y9,o3,q3,uk,hg]
    ·linarith only[y3,q1,o9,q2,y5,q6,y8,o8,av,ie,y2,un,y9,o3,q3,hg]
  ·rcases hf with q6|q6
   ·linarith only[o9,q2,o0,y8,o8,ie,q6,y2,y3,ut,y9,o3,q3,um,hg]
   ·rcases h.far1 hg more q2 with q1|q1
    ·rcases step53 r (281) with q4|q4
     ·linarith only[y5,q2,ie,o9,h.q.ha,y8,o8,av,q6,y2,h.pay.pole.1,q4,y9,q1,q3,hg]
     ·rcases h.uCases with q0|⟨q0,j1,j9,f0,f6⟩
      ·rcases step53 k (115) with q5|q5
       ·linarith only[q2,ie,q5,cm,o9,y8,o8,y5,y2,q0,ut,y9,q1,q3,q4]
       ·rcases h.vCases with j3|⟨j3,f7,g2,g3,f8,g4⟩
        ·linarith only[cm,q2,j3,o0,ie,q4,q5,y8,y2,q0,ut,y9,q1,q3]
        ·linarith only[hg,q2,j3,o0,o9,y8,o8,f7,q6,y2,q0,ut,y9,q1,q3,ie]
      ·linarith only[hg,q2,y3,j9,j1,o9,y8,o8,uv,q6,y2,ie,y9,q1,q3,y5]
    ·linarith only[y5,q2,cm,ie,h.q.ha,q6,o8,o9,y3,y2,av,ut,y9,o3,q3,q1]
  ·rcases id hp with q6|⟨q6,q8⟩|q6
   ·linarith only[q6,q2]
   ·linarith only[y2,o9,ie,her,y8,o8,y3,cm,o0,ut,q8,o3,f1,um,q2]
   ·linarith only[hw,y1,ie,her,y8,cm,o0,av,ut,y9,o3,f1,um,q6]
  ·linarith only[hw,y1,ie,her,y8,ut,cm,av,o0,y9,o3,f1,um,q2]
  ·linarith only[hw,y1,ie,her,y8,av,cm,o0,ut,y9,o3,q3,um,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pos;have y3:=h.q.he.1;have y5:=h.q.hv.1;have y8:=h.q.hc;have o0:=h.q.hi;have o8:=h.b0;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q6|q6
    ·linarith only[hk,y3,o9,h.q.ha,q6,y8,o8,ie,y5,y2,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[o9,hk,o0,q6,y8,o8,ie,y2,y3,ut,wax0,hX,wax1,lmu,um,hg]
   ·rcases nu with q6|q6
    ·linarith only[hk,y3,o9,h.q.ha,q6,y8,o8,ie,y5,y2,av,ut,wax3,wax0,hg,xmu,wax1]
    ·linarith only[o9,hk,o0,q6,y8,o8,ie,y2,y3,ut,wax3,wax0,hg,xmu,um,wax1]
   ·rcases nu with q6|q6
    ·linarith only[hk,y3,o9,h.q.ha,wax0,y8,o8,ie,y5,y2,av,ut,hg,q6,xmu,lmu,wax3]
    ·linarith only[o9,hk,o0,wax0,y8,o8,ie,y2,y3,ut,hg,q6,xmu,lmu,um,wax3]
   ·linarith only[h.q.hr,y3,ur,ie,y8,o8,o9,o0,y2,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q6|q6
   ·linarith only[hk,y3,o9,h.q.ha,q6,y5,o8,ie,cm,y2,av,ut,y,hX,hL,lmu,q9]
   ·linarith only[o9,hk,o0,q6,ie,o8,h.q.hs,cm,y2,ur,ut,y,rv,xmu,lmu,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.floor;have y2:=h.pay.pos;have y3:=h.q.he.1;have y4:=h.q.he.2;have y5:=h.q.hv.1;have y6:=h.q.hv.2;have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o2:=h.q.ha;have o3:=h.q.hX;have o8:=h.b0;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2⟩
  ·specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,o8,y6,y5,o9,o2,wax0,hg]
   ·linarith only[y5,o2,y6,wax0,o8,hw,o9,high.eq,hg]
   ·linarith only[hw,y5,ut,av,ie,o9,y8,o8,o2,hg,high.eq,y2,wax1,o3,wax2,wax0]
   ·rcases step53 r (230) with q6|q6
    ·rcases splitGap53 h.q.hp (by decide) (114) with q1|q1
     ·linarith only[q1,high.eq,y4,y5,o2,o9,o8,hg,y6,wax0]
     ·linarith only[q1,high.eq,o9,o2,q6,o8,wax0,hg,y5,ie]
    ·rcases h.uCases with q1|⟨q1,q7,j5,j0,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with q4|q4
      ·rcases h.vCases with q0|⟨q0,j1,j9,f0,f6,g5⟩
       ·linarith only[q4,y2,q1,q6,wax0,y8,o8,q0,o9,cm,ut,y9,o3,wax1,o0]
       ·linarith only[q4,wax0,y4,f0,j1,hg,high.eq]
      ·rcases step53 k (141) with q0|q0
       ·linarith only[q4,cm,y2,q1,q0,ie,y8,o8,o9,ut,y9,o3,wax1,y5,wax0]
       ·linarith only[q4,y3,q0,y2,o0,y8,wax0,cm,ut,y9,o3,wax1,q1,ie]
     ·rcases step53 k (141) with q4|q4
      ·rcases step53 e (0) with q0|q0
       ·linarith only[o9,y5,ie,q4,o8,hg,j5,high.eq,q0,wax0]
       ·linarith only[hg,y5,q7,y6,o9,y8,o8,q0,j5,high.eq,um,y9,o3,wax1,y2,wax0]
      ·rcases h.fix with q0|⟨q0,j1,j9⟩
       ·linarith only[q7,q0]
       ·rcases h.cash67 with q5|⟨q5,j8⟩
        ·linarith only[q5,q7]
        ·rcases step53 r (232) with j3|j3
         ·linarith only[j3,j5,q4,hg,high.eq,wax0]
         ·linarith only[y2,o0,q4,high.eq,uv,cm,y8,y3,j8,j3,y9,o3,wax1,q1,wax0]
   ·linarith only[o8,high.eq,o9,y3,y5,y8,ie,y2,hg,av,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q6|q6
    ·rcases step53 k (165) with q1|q1
     ·linarith only[high.eq,y5,y6,o2,o9,o8,hg,q1,wax0]
     ·linarith only[la,o8,av,q1,high.eq,y8,o2,y2,hg,q6,h.pay.pole.1,un,y9,wax1,wax2,wax0]
    ·rcases h.uCases with q1|⟨q1,q7,j5,j0,f9⟩
     ·rcases h.highCash64 high with ⟨q4,j6⟩|q4|⟨q4,j6,f4,g0⟩|⟨q4,j6,f4,g0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·linarith only[q4,q1,q0]
       ·rcases step53 k (166) with q5|q5
        ·linarith only[q1,o8,o9,q6,y8,cm,q0,y5,y2,q5,y9,wax1,wax2,ie,wax0]
        ·linarith only[q6,q1,y8,q0,q5,y3,y2,cm,o0,y9,wax1,wax2,ie,wax0]
      ·linarith only[ie,high.eq,q6,y2,y3,cm,q9,q1,o0,ut,y9,wax1,wax2,q4,wax0]
      ·linarith only[ut,high.eq,q1,o9,ie,y8,o8,hg,y2,y5,j6,y9,wax1,wax2,y3,wax0]
      ·linarith only[y1,y4,high.eq,o9,y6,y8,o8,f4,hg,q1,ut,y9,wax1,wax2,y5,wax0]
     ·linarith only[o8,high.eq,o9,y2,j5,ie,y8,y3,hg,q7,y5,y9,wax1,wax2,uv,wax0]
   ·rcases h.mains60 high with ⟨q6,q8⟩|⟨q6,q8,j4,j2⟩|⟨q6,q8,j4,j2⟩|⟨q6,q8,j4,j2,f3⟩|⟨q6,q8,j4,j2,f3⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q6,q1]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q4|q4
      ·rcases splitGap53 h.modT (by decide) (87) with q0|q0
       ·rcases step53 r (170) with q5|q5
        ·linarith only[ie,hg,o2,y5,y6,lm,q5]
        ·linarith only[y1,cm,q5,high.w2,q4,q9,q0,q7,lm,high.eq,av,wax1,o3,wax2,wax0]
       ·rcases step53 r (170) with q5|q5
        ·linarith only[hg,y6,y5,q5,o2,lm,ie]
        ·linarith only[cm,q4,high.w2,high.eq,lm,y8,ie,q7,q5,av,y1,wax1,o3,wax2,wax0]
      ·rcases h.uCases with q0|⟨q0,j1,j9,f0,f6⟩
       ·rcases step53 k (213) with q5|q5
        ·linarith only[y5,cm,high.eq,ie,q9,q4,q7,y1,q5,q0,wax1,o3,wax2,lm,wax0]
        ·rcases h.vCases with j3|⟨j3,f7,g2,g3,f8,g4⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j7|j7
          ·linarith only[y1,o0,j7,y3,ay,high.eq,q9,ie,q7,wax0,q0,wax1,o3,wax2,q4,cm]
          ·rcases step53 T (347) with f5|f5
           ·linarith only[f5,o0,wax0,ya,high.eq,y8,j3,q7,j7,q5,q0,wax1,o3,wax2,y3,cm]
           ·linarith only[q5,f5,cm,q4,high.eq,y8,j3,y3,y1,o0,wax1,o3,wax2,q0,wax0]
         ·linarith only[q6,f8]
       ·rcases step53 k (213) with q5|q5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j3|j3
         ·linarith only[y5,high.eq,q4,ay,lm,q9,j3,q5,ie,wax0]
         ·rcases step53 r (172) with j7|j7
          ·linarith only[y5,ie,lm,j7,j3,hg,q4,ya]
          ·linarith only[y5,cm,high.eq,high.w5,y1,q9,q7,j7,q5,um,wax1,o3,wax2,ie,wax0]
        ·rcases step53 r (172) with j3|j3
         ·linarith only[q5,j9,high.eq,j3,wax0,hg]
         ·rcases splitGap53 h.q.hp (by decide) (86) with j7|j7
          ·linarith only[y1,j7,wax0,cm,uv,o0,q7,y8,q5,q0,wax1,o3,wax2,j3,high.eq]
          ·linarith only[y1,o0,wax0,y3,high.eq,j7,uv,q7,q5,y8,q0,wax1,o3,wax2,cm]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q4|q4
      ·linarith only[y5,y6,q8,q4,lm,hg,high.eq,o2]
      ·linarith only[j2,high.eq,q4,j4,ie,cm,q9,high.w2,q6,ut,wax1,o3,wax2,q1,wax0]
     ·rcases h.vCases with q4|⟨q4,j6,f4,g0,g6,g7⟩
      ·rcases h.highCash64 high with ⟨q0,j1⟩|q0|⟨q0,j1,j9,f0⟩|⟨q0,j1,j9,f0⟩
       ·linarith only[q6,q0]
       ·linarith only[j2,high.eq,y3,o0,ie,q9,cm,q1,q6,ut,wax1,o3,wax2,q0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·linarith only[j1,ay,q5]
        ·rcases step53 p (829) with j3|j3
         ·linarith only[f0,high.eq,q4,j3,ie,q1,q9,q8,cm,q6,ut,wax1,o3,wax2,wax0]
         ·linarith only[q8,high.eq,q4,y3,y8,j1,j3,o0,q6,ut,wax1,o3,wax2,cm,wax0]
       ·linarith only[f0,q4,q8,o0,high.eq,q9,cm,j9,q6,ut,wax1,o3,wax2,q1,wax0]
      ·linarith only[j2,ie,q4,high.eq,q9,o0,cm,q1,uv,ut,wax1,o3,wax2,j6,wax0]
    ·rcases h.vCases with q1|⟨q1,q7,j5,j0,f9,g8⟩
     ·rcases step53 k (213) with q4|q4
      ·linarith only[lm,q1,q9,y4,q8,q4,high.eq,wax0]
      ·linarith only[j2,high.eq,j4,hg,y8,q4,q8,q1,q6,ut,wax1,o3,wax2,o0,wax0]
     ·linarith only[o0,j4,high.w2,y4,q1,q7]
    ·linarith only[j2,o0,y3,high.eq,lm,q9,q8,cm,q6,ut,wax1,o3,wax2,ie,wax0]
    ·linarith only[j2,y3,cm,q8,high.eq,q9,o0,lm,q6,ut,wax1,o3,wax2,ie,wax0]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q6,q8⟩|⟨q6,q8,j4,j2⟩|⟨q6,q8,j4,j2⟩|⟨q6,q8,j4,j2,f3⟩|⟨q6,q8,j4,j2,f3⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q6,q1]
      ·rcases splitGap53 h.q.hp (by decide) (85) with q4|q4
       ·linarith only[y5,cm,av,high.w2,q4,y8,y1,q7,lm,ie,un,y9,o3,y7,wax0]
       ·linarith only[y1,cm,q4,high.eq,q9,o0,q7,av,ie,y3,y9,o3,y7,lm,wax0]
     ·linarith only[j2,high.eq,o0,q8,y3,q9,cm,y5,q6,ut,y9,o3,y7,high.w2,wax0]
     ·linarith only[j2,o0,cm,q8,high.w2,q9,ie,q6,lm,ut,y9,o3,y7,high.eq,wax0]
     ·linarith only[j2,o0,y3,high.eq,lm,q9,q8,cm,q6,ut,y9,o3,y7,ie,wax0]
     ·linarith only[j2,o0,cm,q8,y3,q9,high.eq,lm,q6,ut,y9,o3,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨q6,q8⟩|⟨q6,q8,j4,j2⟩|⟨q6,q8,j4,j2⟩|⟨q6,q8,j4,j2,f3⟩|⟨q6,q8,j4,j2,f3⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q6,q1]
      ·linarith only[y1,cm,y3,ie,high.eq,q9,o0,q7,high.w2,av,lm,y9,o3,wax1,ge8]
     ·linarith only[j2,high.eq,y5,q8,y3,q9,cm,o0,high.w2,av,ut,y9,o3,wax1,ge8]
     ·linarith only[j2,ie,cm,q8,o0,q9,high.w2,q6,lm,ut,y9,o3,wax1,high.eq,ge8]
     ·linarith only[j2,lm,y3,high.eq,q8,q9,o0,cm,q6,ut,y9,o3,wax1,ie,ge8]
     ·linarith only[j2,o0,cm,q8,y3,q9,high.eq,lm,q6,ut,y9,o3,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,high.eq,y3,f2,o2,lm,o8,ie,o9,y2,av,ut,y9,o3,y,q9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,f2,y3,o2,lm,high.eq,o8,ie,o9,y2,av,ut,y9,o3,y,q9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o0,high.eq,y3,o2,f2,lm,o8,ie,o9,y2,av,ut,y9,o3,y,q9]
