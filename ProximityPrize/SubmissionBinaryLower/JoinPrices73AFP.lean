import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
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
theorem A32Case73x300cAllb4m0u0:Rules53 .a 32 ⟨714409930403648,714409930403648,-1301995009454720,241962165294188,409035339433172,-650997504727360,-21449742927508,0,175427333388497,1301995009454720,14548323296192,35848894991328,-383120178704458,86946883270548,32870232494305,11424013516956,14491147211758⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o4:=h.q.hr;have o5:=h.q.ha;have o6:=h.q.hX;have o7:=h.oddLimit;have o8:=h.limit;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q6,q5,j5,g6⟩|⟨q6,q5,j5,g6,g9⟩|⟨q6,q5⟩|⟨q6,q5,j5⟩|⟨q6,q5⟩|⟨q6,q5,j5⟩|⟨q6,q5,j5⟩|⟨q6,q5⟩
  ·linarith only[o1,o3,o9,y5,y2,un,ezr,erz,q6,q5,j5,g6]
  ·linarith only[o1,o3,y5,y2,un,ezr,erz,q6,q5,j5,g6,g9]
  ·rcases h.noGPay with q2|⟨q2,j8⟩|q2
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩
    ·rcases h.cash67 with q0|⟨q0,j1⟩
     ·linarith only[o1,o2,o6,o0,o9,re,ut,rb,erz,az,hz.hw,q6,q5,q9,q0]
     ·linarith only[o1,o2,o6,o9,o8,y5,y4,o7,re,av,yn,erz,az,q6,q5,j1]
    ·linarith only[o1,o2,o6,y6,o5,o9,o8,ut,rb,ez,q6,q5,q2,q1,q9]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o6,y6,o5,o9,o8,ut,ez,q6,q5,q2,q1,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o4,o9,y2,ezr,erz,q6,q5,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,q6,q5,q1,q0]
     ·linarith only[o1,o2,o6,y6,o4,o9,o8,y2,un,ez,ezr,erz,q6,q5,j1]
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,ut,erz,q6,q5,q1,q8,q0]
     ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q2,q0]
     ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,erz,q6,q5,q2,q1,q0]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.zero66 with q3|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[o1,o2,o6,y8,y9,o0,o9,o8,y5,ut,q6,q5,q2,q1,q3]
      ·rcases h.alignedZero73 q1 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o9,y2,re,ezr,erz,q6,q5,q2,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,re,ut,erz,q6,q5,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,erz,q6,q5,q2,q8,q7]
        ·linarith only[o1,o2,o6,y6,o9,o8,y2,un,ezr,erz,q6,q5,q0,q7,f7]
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,ezr,erz,q6,q5,q2,q8,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,erz,q6,q5,q2,q8,q7]
        ·linarith only[o1,o2,o6,y6,o3,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,erz,q6,q5,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,o8,ut,ezr,erz,q6,q5,q7]
      ·linarith only[o1,o2,o6,o0,o9,y5,y2,un,ezr,erz,q6,q5,q2,q8,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,y6,h.q.hs,o9,y2,ez,ezr,erz,q6,q5,q2,q8,q0]
    ·linarith only[o1,o2,o6,o0,o9,ut,ezr,erz,q6,q5,q1,j6,q8]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,un,ezr,q6,q5,q2,q8,q4]
       ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,q6,q5,q1,q4]
      ·rcases alignedPay with q4|⟨q4,j2⟩
       ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,q6,q5,q2,q8,j7,q4]
       ·linarith only[o1,o2,o6,y6,o9,o8,y2,un,ezr,erz,q6,q5,q0,q4,j2]
      ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,y2,ezr,erz,q6,q5,q8,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,q6,q5,q2,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q2,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,ezr,erz,q6,q5,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,erz,q6,q5,q2,q1,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,y6,o0,o4,o9,y2,un,ezr,q6,q5,q2,q8,j1]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.zero66 with q3|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[o1,o2,o6,y8,y9,o0,o9,o8,y5,ut,q6,q5,q2,q1,q3]
      ·rcases h.alignedZero73 q1 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,o9,y2,ezr,erz,q6,q5,q2,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,q6,q5,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,o0,o4,o9,y2,re,ezr,erz,q6,q5,q2,q8,q7]
        ·linarith only[o1,o2,o6,y6,o9,o8,y2,un,ezr,erz,q6,q5,q0,q7,f7]
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,ut,ezr,erz,q6,q5,q1,q8,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,o0,o4,o9,y2,ezr,erz,q6,q5,q2,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q2,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,ezr,erz,q6,q5,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,erz,q6,q5,q2,q1,q7]
      ·linarith only[o1,o2,o6,o0,o9,y2,rb,ez,ezr,erz,q6,q5,q2,q8,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,y6,t2,t3,o9,y2,ez,ezr,erz,q6,q5,q2,q8,q0]
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·linarith only[o1,o2,o6,o0,o9,re,ut,rb,erz,az,hz.hw,q6,q5,j8,q1]
    ·linarith only[o1,o2,o6,y6,o9,o8,y5,y4,o7,ur,yn,erz,az,q6,q5,q9]
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩
    ·rcases h.cash67 with q0|⟨q0,j1⟩
     ·linarith only[o1,o2,o6,o0,o9,re,ut,rb,erz,az,hz.hw,q6,q5,q9,q0]
     ·linarith only[o1,o2,o6,t2,t3,o9,o8,y5,o7,ur,yn,erz,az,q6,q5,q2,j1]
    ·linarith only[o1,o2,o6,y8,o0,o9,o8,y2,un,ezr,erz,q6,q5,q2,q9]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o6,y6,o3,o9,o8,ut,ez,ezr,q6,q5,q2,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o4,o9,ut,ezr,erz,q6,q5,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,q6,q5,q1,q0]
     ·linarith only[o1,o2,o6,y6,o0,o9,o8,y2,un,ezr,erz,q6,q5,q0,j1]
     ·linarith only[o1,o2,o6,y6,o0,o9,ut,ezr,erz,q6,q5,q1,j6,q0]
     ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q8,q0]
     ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,ezr,erz,hz.hw,q6,q5,q0]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.zero66 with q3|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[o1,o2,o6,y8,o3,o0,o9,o8,y2,rb,ezr,q6,q5,q2,q3]
      ·rcases h.alignedZero73 q1 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,y9,o9,y2,un,ezr,erz,q6,q5,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,q6,q5,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,y6,o9,y2,re,un,ezr,erz,q6,q5,j2,q7]
        ·linarith only[o1,o2,o6,y6,o0,o9,o8,y2,un,ezr,erz,q6,q5,q7,f7]
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,av,ezr,erz,q6,q5,q8,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,erz,q6,q5,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o3,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,ezr,erz,q6,q5,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q8,q7]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
       ·exfalso;linarith only[q1,q4]
       ·linarith only[o1,o2,o6,y8,o3,o0,o9,y2,rb,ezr,q6,q5,q2,q3,q4]
       ·linarith only[o1,o2,o6,o3,o5,o9,ut,erz,q6,q5,q1,q8,q0,q3,q4]
       ·linarith only[o1,o2,o6,y6,o9,y2,un,ezr,erz,q6,q5,q3,j2]
       ·linarith only[o1,o2,o6,o5,o9,ut,av,ez,erz,q6,q5,q8,q0,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o9,y2,un,ezr,erz,q6,q5,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o5,o9,y2,ezr,erz,q6,q5,q8,q3,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,o3,o0,o9,y2,ezr,erz,q6,q5,q8,j1,ve,vr]
    ·linarith only[o1,o2,o6,o0,o9,ut,ezr,erz,q6,q5,q1,j6,q8]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,y9,o9,y2,un,ezr,erz,q6,q5,q3,q4]
       ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,q6,q5,q1,q4]
      ·rcases alignedPay with q4|⟨q4,j2⟩
       ·linarith only[o1,o2,o6,y6,o9,y2,re,un,ezr,erz,q6,q5,j7,q4]
       ·linarith only[o1,o2,o6,y6,o0,o9,o8,y2,un,ezr,erz,q6,q5,q4,j2]
      ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,ut,ezr,erz,q6,q5,q8,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,erz,q6,q5,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,y2,un,ezr,erz,q6,q5,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,ezr,erz,q6,q5,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q8,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,o3,o0,o9,y2,ezr,q6,q5,q2,q8,j1,ve,vr]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,y9,o4,o9,y2,ezr,erz,q6,q5,q3,q4]
       ·linarith only[o1,o2,o6,y6,y9,o9,o8,ut,ez,ezr,erz,q6,q5,q1,q4]
      ·rcases alignedPay with q4|⟨q4,j2⟩
       ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,erz,q6,q5,j7,q4]
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,y2,un,ezr,erz,q6,q5,j2]
      ·linarith only[o1,o2,o6,y6,o0,o4,o9,y5,ut,ezr,erz,q6,q5,q8,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o4,o9,y2,un,ezr,erz,q6,q5,q8,q3,q4]
       ·linarith only[o1,o2,o6,o0,o9,o8,y2,re,ezr,erz,hz.hw,q6,q5,q0,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,y2,ezr,erz,q6,q5,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,o8,y2,ezr,erz,q6,q5,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,o3,o0,o9,y2,ezr,q6,q5,q2,q8,j1,ve,vr]
  ·linarith only[o1,o2,o6,o0,o5,y5,y4,o7,re,yn,rb,ezr,erz,q6,q5,j5]
  ·linarith only[o1,o2,o6,o0,o4,o5,o9,y5,y4,re,rb,ezr,erz,q6,q5]
  ·rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
   ·rcases h.fix with q1|⟨q1,q9,j6⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
     ·linarith only[o1,o2,y8,o9,y5,y4,ut,av,uk,ez,kwz,q6,q5,j5,q0]
     ·rcases h.zeros60 with ⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7,f3,f8⟩|⟨q3,j7,f3,f8⟩|⟨q3,j7,f3,f8⟩|⟨q3,j7,f3,f8⟩|⟨q3,j7,f3,f8⟩
      ·exfalso;linarith only[q1,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·rcases step53 r (8) with q7|q7
        ·linarith only[o1,o2,o3,t2,t3,o9,y5,ut,q6,q5,j5,q2,q1,q0,q7]
        ·linarith only[o1,o2,o3,o9,y5,ut,ay,ez,q6,q5,j5,q2,q1,j7,q4,q7]
       ·rcases step53 k (0) with q7|q7
        ·rcases step53 r (8) with j3|j3
         ·linarith only[o1,o2,t2,t3,o9,y5,ut,q6,q5,j5,q2,q1,q0,q7,j3]
         ·linarith only[o1,o2,y9,t2,t3,o9,y5,ut,ez,q6,q5,j5,q1,q7,j3]
        ·linarith only[o1,o2,y8,o3,o9,y5,ut,q6,q5,j5,q2,q1,q0,q7]
      ·linarith only[o1,o2,y6,o3,h.q.hK,o9,y2,y4,um,ez,q6,q5,j5,j7,f3]
      ·linarith only[o1,o2,y8,o3,o0,h.q.hK,o9,y5,ut,q6,q5,j5,q1,j7,f3]
      ·linarith only[o1,o2,y8,t2,t3,o9,y2,y4,uv,rb,ez,q6,q5,j5,j7,f3]
      ·linarith only[o1,o2,y8,t2,t3,o9,y4,av,rb,ez,q6,q5,j5,j7,f3,f8]
      ·linarith only[o1,o2,y8,t2,t3,o9,ut,av,rb,ez,q6,q5,j5,j7,f3,f8]
    ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
      ·linarith only[o1,o2,y8,o9,y5,av,uk,ez,kwz,q6,q5,j5,q1,j6,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q1,q0,q4]
       ·rcases step53 k (0) with q7|q7
        ·linarith only[o1,o2,t2,t3,o9,y5,ez,q6,q5,j5,q2,q0,q3,q4,q7]
        ·linarith only[o1,o2,y8,o3,o9,y5,q6,q5,j5,q2,q0,q3,q4,q7]
     ·rcases h.cash67 with q3|⟨q3,j7⟩
      ·exfalso;linarith only[q1,q3]
      ·rcases splitGap53 h.q.hp (by decide) (3) with q4|q4
       ·linarith only[o1,o2,y8,o9,y5,uk,ez,kwz,q6,q5,j5,q0,f0,j7,q4]
       ·rcases step53 T (10) with q7|q7
        ·linarith only[o1,o2,o3,o9,uk,ez,q6,q5,j5,q2,q0,f0,j7,q4,q7]
        ·linarith only[o1,o2,y8,o3,o9,y5,uv,uk,q6,q5,j5,q2,q4,q7]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q1|⟨q1,q9⟩
    ·linarith only[o1,o2,t2,t3,o9,y5,y2,av,ez,q6,q5,j5,j8,f1,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (4) with q0|q0
     ·exfalso;linarith only[q6,q2,ve,q9,q0]
     ·linarith only[o1,o2,o3,o0,o9,y5,ut,av,q6,q5,j5,j8,q1,q0]
  ·linarith only[o1,o2,o6,y6,o3,t2,t3,y5,um,ut,ez,kwz,q6,q5,j5]
  ·linarith only[o1,o2,o6,y6,o3,h.q.hK,o9,y5,ut,uv,ez,kwz,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have o2:=h.q.hL;have o6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q6,q5⟩|⟨q6,q5,j5⟩|⟨q6,q5,j5⟩|⟨q6,q5⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hc,o2,o6,y6,h.q.hi,h.q.hv.2,h.q.hK,h.q.hs,h.cz,y4,um,ut,av,hg,q5,q2]
   ·linarith only[h.q.hc,o2,o6,y6,h.q.ha,h.b0,h.so,h.cz,y5,y2,y4,av,hg,ie,q6,q5,q2]
  ·rcases hf with q2|q2
   ·linarith only[h.q.hc,o2,o6,h.q.hs,h.b0,h.so,h.cz,y2,y4,uv,av,hg,ie,lf,q6,j5,q2]
   ·linarith only[h.q.hc,o2,o6,y6,h.q.ha,h.b0,h.so,h.cz,y5,y4,ut,av,hg,ie,q5,j5,q2]
  ·linarith only[o6,y6,h.q.hi,h.b0,h.so,h.cz,y5,ut,uv,cm,ie,gr,her,q6,q5,j5]
  ·linarith only[o2,o6,h.q.he.2,h.q.hi,h.cz,y2,y4,uv,av,cm,ie,gr,her,hw,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o3:=h.q.hi;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o3,o0,h.q.ha,t2,t3,o9,y5,y2,av,hg,hs,hL,hX,wax0,wax1,q2]
    ·linarith only[o1,y6,o3,o0,h.q.hK,h.q.hs,o9,y4,um,ut,av,hg,hX,lmu,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,h.q.ha,t2,t3,o9,y5,y4,ut,av,hg,ie,hs,xmu,wax0,wax1,wax3,q2]
    ·linarith only[o1,y6,o3,t2,t3,o9,y5,y2,uv,hg,ie,hk,xmu,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,h.q.he.2,o3,h.q.ha,h.q.hK,o9,y5,y2,av,hg,ie,hs,lmu,xmu,wax0,wax3,q2]
    ·linarith only[o1,y6,t2,t3,o9,y5,y4,ut,uv,av,hg,ie,hk,lmu,xmu,wax0,wax3,q2]
   ·linarith only[o3,h.q.hs,t2,t3,o9,y5,ut,ur,cm,ie,hk,rv,j0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o1,y6,o3,o0,h.q.ha,h.q.hs,o9,y5,y2,av,hs,hL,lmu,xmu,j0,y,q2]
   ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
    ·exfalso;linarith only[j0,q1]
    ·linarith only[y6,o3,o0,h.q.hK,h.q.hs,t2,t3,o9,h.limit,y5,y2,av,lmu,xmu,j0,y,q2,q9]
    ·rcases nearDiv53 nuq with q0|⟨q0,j1⟩
     ·linarith only[y6,o3,o0,h.q.hs,o9,y4,um,ut,av,hk,lmu,xmu,y,q2,q1,q9,q0]
     ·linarith only[y6,o3,t2,t3,o9,y5,ut,ur,ie,hk,rv,xmu,y,q1,q9,q0,j1]
    ·linarith only[y6,o3,o0,h.q.hK,t2,t3,o9,h.limit,y2,y4,av,cm,rb,lmu,xmu,y,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y9:=h.q.hv.1;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f6⟩|⟨j0,f6⟩|⟨j0,f6⟩
  ·specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o1,o5,h.q.hs,t2,t3,o9,y5,ut,av,hg,ie,hw,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[o1,o2,y6,t2,t3,o9,y5,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o1,o6,y6,o5,t2,t3,o9,y5,y2,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o1,o2,o6,y6,o5,t2,t3,o9,y5,y2,y4,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[o1,y6,o5,t2,t3,o9,y5,y2,y4,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·exfalso;linarith only[h.q.he.2,y9,o5,t2,hg,ie,la,high.eq,wax0,q1]
     ·exfalso;linarith only[y9,o5,t2,t3,hg,ie,high.eq,wax0,q2,q1]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
       ·linarith only[o2,o3,t2,t3,o9,y5,ut,cm,j0,wax0,wax1,wax2,q2,q1,q0,q3]
       ·rcases step53 k (21) with q4|q4
        ·linarith only[o2,y9,o5,t2,t3,o9,y5,ut,cm,ie,high.eq,wax0,wax1,wax2,q0,q3,q4]
        ·linarith only[o2,o3,o9,y5,ut,cm,ie,j0,wax0,wax1,wax2,q1,q0,q3,q4]
      ·rcases step53 k (21) with q3|q3
       ·rcases step53 e (0) with q4|q4
        ·exfalso;linarith only[y9,t2,t3,av,hg,ie,high.eq,wax0,q0,q3,q4]
        ·linarith only[o1,o2,h.q.hv.2,t2,t3,o9,y5,av,hg,high.eq,wax0,wax1,wax2,q0,j1,q3,q4]
       ·rcases h.fix with q4|⟨q4,j2,j9⟩
        ·exfalso;linarith only[j1,q4]
        ·rcases h.cash67 with q7|⟨q7,f7⟩
         ·exfalso;linarith only[j1,q7]
         ·linarith only[o1,o2,y6,o3,o9,y5,uv,cm,high.eq,wax0,wax1,wax2,q1,f0,q3,f7]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,q9,q8,q0]
      ·linarith only[o2,o3,o9,y5,ut,uv,cm,ie,high.eq,j0,wax0,wax1,wax2,q1,q9,q0]
   ·rcases h.mains60 high with ⟨q2,j8⟩|⟨q2,j8,f4,f1⟩|⟨q2,j8,f4,f1⟩|⟨q2,j8,f4,f1,f5⟩|⟨q2,j8,f4,f1,f5⟩
    ·rcases h.cash67 with q1|⟨q1,q9⟩
     ·exfalso;linarith only[q2,q1]
     ·linarith only[o6,h.q.he.2,o3,o9,y4,un,av,cm,ie,lm,high.eq,j0,wax0,wax1,wax2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·linarith only[o6,o5,o9,y5,y2,av,cm,lm,high.w2,high.w5,wax0,wax1,wax2,j8,f1,q1]
     ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
      ·rcases step53 p (79) with q3|q3
       ·linarith only[o6,y6,o9,ut,cm,high.eq,j0,wax0,wax1,wax2,q2,j8,f1,q1,q0,q3]
       ·linarith only[o6,o3,o9,ut,cm,ie,high.eq,j0,wax0,wax1,wax2,q2,j8,q1,q0,q3]
      ·linarith only[o6,o3,o9,ut,av,cm,ie,high.eq,high.w2,j0,wax0,wax1,wax2,f1,q0,j1]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·linarith only[o6,o3,o5,o9,ut,cm,lm,high.eq,j0,wax0,wax1,wax2,q2,j8,f1,q1]
     ·linarith only[o6,o3,o9,ut,av,cm,high.eq,high.w2,j0,wax0,wax1,wax2,f4,f1,q1,q9]
    ·linarith only[o6,y6,o3,h.q.hv.2,o9,ut,cm,lm,high.eq,j0,wax0,wax1,wax2,q2,j8,f1]
    ·linarith only[o6,y6,o3,h.q.hv.2,o5,o9,ut,av,cm,lm,high.eq,j0,wax0,wax1,wax2,f1]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o2,o6,y6,o9,y4,ut,uv,av,cm,ie,lm,high.w2,high.w5,j0,wax0,wax1]
    ·linarith only[o2,o6,y6,o9,y5,y4,ut,uv,av,cm,high.eq,high.w2,high.w5,j0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o5,t2,t3,o9,y5,y2,y4,av,hw,high.eq,high.w2,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o5,t2,t3,o9,y5,y4,ut,av,hw,high.eq,high.w2,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o5,t2,t3,o9,y5,y2,y4,av,cm,hw,high.eq,high.w2,f6,y]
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
theorem A32Case73x307cAllb8m1u1:RulesB72 .a 32 ⟨2662759744632494426326503121783520,2662759744632494426326503121783520,-4428032495803813017734775025327040,1015970674912372686270001941580552,1198045572989533822597385571082968,-2214016247901906508867387512663520,-269337344204118655206504182293816,0,226414847845246389536551117529251,2885308350881092582233492317914272,44433926629548486608064419287392,-291022638309616688641654433491088,-1058311852653117886552416271010948,162524620952835502011048974500117,91404971061708821706138069414431,116942819719996370078889625643923,22790900616419565966079674428097⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o4:=h.q.hr;have o5:=h.q.ha;have o6:=h.q.hX;have o7:=h.oddLimit;have o8:=h.limit;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q6,q5,j5,g6⟩|⟨q6,q5,j5,g6,g9⟩|⟨q6,q5⟩|⟨q6,q5,j5⟩|⟨q6,q5⟩|⟨q6,q5,j5⟩|⟨q6,q5,j5⟩|⟨q6,q5⟩
  ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
   ·linarith only[o1,o3,o9,y5,y2,ezr,erz,boost0,q6,q5,j5,g6,q2]
   ·linarith only[o1,t2,t3,o9,y5,y4,o7,un,av,yn,ezr,erz,boost1,q6,q5,j5,g6,q2]
  ·linarith only[o1,o3,y5,un,ezr,erz,boost0,boost1,q6,q5,j5,g6,g9]
  ·rcases h.fix with q2|⟨q2,j8,f4⟩
   ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
    ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,um,erz,az,boost0,boost1,q6,q5,j1]
     ·linarith only[o1,o2,o6,y6,o9,o8,y5,ut,av,rb,ez,boost1,q6,q5,q1,j1]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·exfalso;linarith only[q2,q3]
      ·linarith only[o1,o2,o6,y6,o9,o8,y5,ut,ez,boost0,boost1,q6,q5,q1,j4,q3]
      ·linarith only[o1,o2,o6,y6,y9,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q3]
      ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,q3]
      ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,o8,ezr,erz,boost0,q6,q5,q2,j7]
      ·linarith only[o1,o2,o6,y6,o0,o4,o9,ut,erz,boost0,q6,q5,q2,q1,f0,q3]
      ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,o8,ezr,erz,boost0,q6,q5,q2,q3]
      ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,erz,boost0,q6,q5,q2,q1,q3]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.zero66 with q4|q4|q4|q4
       ·exfalso;linarith only[q2,q4]
       ·linarith only[o1,o2,o6,y8,y9,o0,o9,o8,ut,boost0,boost1,q6,q5,q1,j4,q4]
       ·rcases h.alignedZero73 q0 j1 with ⟨q7,alignedPay⟩|⟨⟨q7,f7⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,o9,re,ezr,erz,boost0,q6,q5,q2,q1,j4,q7,j3]
         ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,j3]
        ·rcases alignedPay with j3|⟨j3,g7⟩
         ·linarith only[o1,o2,o6,y6,o4,o9,un,ezr,erz,boost0,q6,q5,q2,q1,j4,j3]
         ·linarith only[o1,o2,o6,y6,o9,o8,un,ezr,erz,boost0,q6,q5,q2,q3,j3,g7]
        ·linarith only[o1,o2,o6,y6,o4,o5,o9,y5,ezr,erz,boost0,q6,q5,q2,j4,q7]
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q7,j3]
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,j3]
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,ezr,erz,boost0,q6,q5,q2,q7,j3]
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,erz,boost0,q6,q5,q2,q1,j3]
       ·linarith only[o1,o2,o6,o0,o9,y5,un,ezr,erz,boost0,q6,q5,q2,q1,j4,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,y6,o9,av,ez,az,boost0,boost1,q6,q5,q1,j4,j7,vr]
     ·linarith only[o1,o2,o6,o0,o9,ut,ezr,erz,boost0,q6,q5,q2,f0,j4]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.zero66 with q4|q4|q4|q4
       ·exfalso;linarith only[q2,q4]
       ·linarith only[o1,o2,o6,y8,y9,o0,o9,o8,y5,ut,boost0,boost1,q6,q5,q1,q4]
       ·rcases h.alignedZero73 q0 j1 with ⟨q7,alignedPay⟩|⟨⟨q7,f7⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,o0,o4,o9,re,ezr,erz,boost0,q6,q5,q2,q1,j4,j3]
         ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,j3]
        ·rcases alignedPay with j3|⟨j3,g7⟩
         ·linarith only[o1,o2,o6,o0,o4,o9,re,ezr,erz,boost0,q6,q5,q2,q1,j4,j3]
         ·linarith only[o1,o2,o6,y6,o9,o8,un,ezr,erz,boost0,q6,q5,q2,q3,j3,g7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,ut,erz,boost0,q6,q5,q2,q1,j4,q7]
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,o4,o9,un,ezr,erz,boost0,q6,q5,q2,j4,q7,j3]
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ezr,erz,hz.hw,boost0,q6,q5,q2,j3]
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q7,j3]
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ezr,erz,hz.hw,boost0,q6,q5,q2,j3]
       ·linarith only[o1,o2,o6,o0,o9,y5,ez,ezr,erz,boost0,q6,q5,q2,q1,j4,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,o0,o4,o9,re,ezr,erz,boost0,q6,q5,q2,q1,j4,j7]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.zero66 with q4|q4|q4|q4
       ·exfalso;linarith only[q2,q4]
       ·linarith only[o1,o2,o6,y8,y9,o0,o9,o8,y5,ut,boost0,boost1,q6,q5,q1,q4]
       ·rcases h.alignedZero73 q0 j1 with ⟨q7,alignedPay⟩|⟨⟨q7,f7⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,o0,o4,o9,re,ut,erz,boost0,q6,q5,q2,q1,j4,j3]
         ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,j3]
        ·rcases alignedPay with j3|⟨j3,g7⟩
         ·linarith only[o1,o2,o6,y6,o4,o9,un,ezr,erz,boost0,q6,q5,q2,q1,j4,j3]
         ·linarith only[o1,o2,o6,y6,o9,o8,un,ezr,erz,boost0,q6,q5,q2,q3,j3,g7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,ut,erz,boost0,q6,q5,q2,q1,j4,q7]
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,o0,o4,o9,re,ezr,erz,boost0,q6,q5,q2,q1,j4,j3]
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ezr,erz,hz.hw,boost0,q6,q5,q2,j3]
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q7,j3]
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ezr,erz,hz.hw,boost0,q6,q5,q2,j3]
       ·linarith only[o1,o2,o6,o0,o9,y5,ez,ezr,erz,boost0,q6,q5,q2,q1,j4,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,o0,o4,o9,re,ezr,erz,boost0,q6,q5,q2,q1,j4,j7]
    ·linarith only[o1,o2,o6,o0,o9,y5,re,ezr,erz,az,hz.hw,boost0,boost1,q6,q5,q9]
    ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩
     ·linarith only[o1,o2,o6,o0,o9,y5,re,ezr,erz,az,hz.hw,boost0,boost1,q6,q5,j1]
     ·linarith only[o1,o2,o6,y6,o3,o9,o8,un,ez,ezr,boost0,boost1,q6,q5,q1,j1]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·exfalso;linarith only[q2,q3]
      ·linarith only[o1,o2,o6,y6,o3,o9,o8,rb,ez,ezr,boost0,boost1,q6,q5,q1,q3]
      ·linarith only[o1,o2,o6,y6,y9,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q3]
      ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,q3]
      ·linarith only[o1,o2,o6,y6,o0,o9,o8,un,ezr,erz,boost0,q6,q5,q2,q3,j7]
      ·linarith only[o1,o2,o6,y6,o0,o9,ut,ezr,erz,boost0,q6,q5,q2,f0,q3]
      ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,q3]
      ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,o8,ezr,erz,boost0,q6,q5,q2,q3]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.zero66 with q4|q4|q4|q4
       ·exfalso;linarith only[q2,q4]
       ·linarith only[o1,o2,o6,y8,o9,o8,y4,rb,ez,ezr,boost0,boost1,q6,q5,q3,q4]
       ·rcases h.alignedZero73 q0 j1 with ⟨q7,alignedPay⟩|⟨⟨q7,f7⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,y9,o4,o9,ezr,erz,boost0,q6,q5,q2,q7,j3]
         ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,j3]
        ·rcases alignedPay with j3|⟨j3,g7⟩
         ·linarith only[o1,o2,o6,y6,y9,o9,un,ezr,erz,boost0,q6,q5,q2,f7,j3]
         ·linarith only[o1,o2,o6,y6,o9,o8,un,ezr,erz,boost0,q6,q5,q2,q3,j3,g7]
        ·linarith only[o1,o2,o6,y6,o4,o5,o9,y5,ezr,erz,boost0,q6,q5,q2,j4,q7]
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,o4,o9,un,ezr,erz,boost0,q6,q5,q2,j4,q7,j3]
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ezr,erz,boost0,q6,q5,q2,j4,j3]
        ·rcases alignedPay with j3|j3
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q7,j3]
         ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,j3]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f7⟩|q7|q7|q7
        ·exfalso;linarith only[q2,q7]
        ·linarith only[o1,o2,o6,o9,o7,un,ay,ez,ezr,boost0,boost1,q6,q5,q1,q3,q4,q7]
        ·linarith only[o1,o2,o6,o9,o7,ut,av,yn,erz,boost0,q6,q5,q2,j4,q3,q4,q7]
        ·linarith only[o1,o2,o6,y6,o4,o9,ezr,erz,boost0,q6,q5,q2,q3,q4,f7]
        ·linarith only[o1,o2,o6,y6,o5,o9,y5,ezr,erz,boost0,q6,q5,q2,j4,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o5,o9,ezr,erz,boost0,q6,q5,q2,j4,q4,q7]
        ·linarith only[o1,o2,o6,y6,o5,o9,y5,ezr,erz,boost0,q6,q5,q2,j4,q4,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,o3,o0,o9,ezr,erz,boost0,q6,q5,q2,j4,j7,ve,vr]
     ·linarith only[o1,o2,o6,y6,o9,ut,ez,ezr,erz,boost0,q6,q5,q2,f0,j4]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.alignedZero73 q0 j1 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,y9,o4,o9,ezr,erz,boost0,q6,q5,q2,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o9,o8,ut,ez,ezr,erz,boost0,q6,q5,q2,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,y6,y9,o9,un,ezr,erz,boost0,q6,q5,q2,j2,q7]
        ·linarith only[o1,o2,o6,y6,o0,o9,o8,un,ezr,erz,boost0,q6,q5,q2,q7,f7]
       ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,o9,un,ezr,erz,boost0,q6,q5,q2,j4,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ezr,erz,boost0,q6,q5,q2,j4,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o4,o9,o8,ezr,erz,boost0,q6,q5,q2,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,o3,o0,o9,ezr,boost0,q6,q5,q2,q1,j4,j7,ve,vr]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.alignedZero73 q0 j1 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,y9,o9,re,ezr,erz,boost0,q6,q5,q2,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,y6,y9,o9,un,ezr,erz,boost0,q6,q5,q2,j2,q7]
        ·linarith only[o1,o2,o6,y6,o0,o9,o8,un,ezr,erz,boost0,q6,q5,q2,q7,f7]
       ·linarith only[o1,o2,o6,y6,o0,o4,o9,ut,ezr,erz,boost0,q6,q5,q2,j4,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,o9,un,ezr,erz,boost0,q6,q5,q2,j4,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ezr,erz,boost0,q6,q5,q2,j4,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,ezr,erz,boost0,q6,q5,q2,j4,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o9,o8,ut,ezr,erz,boost0,q6,q5,q2,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,o3,o0,o9,ezr,erz,boost0,q6,q5,q2,j4,j7,ve,vr]
   ·linarith only[o1,o2,o6,o0,o9,y5,re,ezr,erz,az,hz.hw,boost0,boost1,q6,q5,f4]
  ·rcases h.fix with q2|⟨q2,j8,f4⟩
   ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
    ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩
     ·linarith only[o1,o2,o6,o5,o8,y5,av,ue,erz,az,boost0,boost1,q6,q5,j5,j1]
     ·linarith only[o1,o2,o6,y6,o8,y5,ut,av,rb,ez,boost1,q6,q5,j5,q1,j1]
     ·linarith only[o1,o2,o6,y6,o8,y5,ut,av,erz,az,boost0,boost1,q6,q5,j5,j4]
     ·linarith only[o1,o2,o6,o0,o8,o7,re,yn,ezr,erz,boost0,boost1,q6,q5,j5,q1,j4]
     ·linarith only[o1,o2,o6,y5,ut,av,ez,erz,boost0,boost1,q6,q5,j5,q1,f0,j4]
     ·linarith only[o1,o2,o6,y8,o0,o8,y5,ezr,erz,boost0,boost1,q6,q5,j5,q1,j4]
     ·linarith only[o1,o2,o6,y8,o0,t2,t3,o8,ezr,erz,boost0,boost1,q6,q5,j5,q1,j4]
    ·linarith only[o1,o2,o6,o5,t2,t3,o8,y5,ezr,erz,az,boost0,boost1,q6,q5,j5,q9]
    ·linarith only[o1,o2,o6,o5,t2,t3,o8,y5,av,ezr,erz,boost0,q6,q5,j5,q2,q1]
   ·linarith only[o1,o2,o6,o5,t2,t3,o8,y5,ezr,erz,az,boost0,boost1,q6,q5,j5,f4]
  ·linarith only[o1,o2,o6,o5,t2,t3,o9,o8,y5,rb,ez,ezr,erz,boost0,boost1,q6,q5]
  ·rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
    ·linarith only[o1,o2,y8,h.q.hs,o9,y5,uk,ez,kwz,boost0,boost1,q6,q5,j5,q1]
    ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·rcases h.zeros60 with ⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩
       ·exfalso;linarith only[q0,q3,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 r (8) with j3|j3
         ·linarith only[o1,o2,o3,t2,t3,o9,y5,boost0,q6,q5,j5,q2,q1,q0,q3,j3]
         ·linarith only[o1,o2,o3,o9,y5,ay,ez,boost0,q6,q5,j5,q2,q0,q3,j2,q7,j3]
        ·rcases step53 k (0) with j3|j3
         ·rcases step53 r (8) with g8|g8
          ·linarith only[o1,o2,o3,t2,t3,o9,y5,kz,boost0,q5,j5,q1,q0,q3,j3,g8]
          ·linarith only[o1,o2,y9,t2,t3,o9,y5,ut,ez,boost0,q6,q5,j5,q4,j3,g8]
         ·linarith only[o1,o2,y8,o3,o9,y5,boost0,q6,q5,j5,q2,q1,q0,q3,j3]
       ·linarith only[o1,o2,y8,t2,t3,o9,y5,uv,boost0,boost1,q6,q5,j5,q3,j2,j9,f2]
       ·linarith only[o1,o2,y8,o3,o0,o9,y5,y4,uk,boost0,q6,q5,j5,q3,j2,j9]
       ·linarith only[o1,o2,y8,t2,t3,o9,y5,y2,y4,uv,boost0,q6,q5,j5,q3,j2,j9]
       ·linarith only[o1,o2,y8,t2,t3,o9,av,rb,ez,boost0,boost1,q6,q5,j5,j2,j9,f2]
       ·linarith only[o1,o2,y8,t2,t3,o9,av,rb,ez,boost0,boost1,q6,q5,j5,j2,j9,f2]
      ·linarith only[o1,o2,y8,o3,t2,t3,o9,y5,un,boost1,q6,q5,j5,q2,q1,q3]
     ·rcases h.fix with q3|⟨q3,j7,f3⟩
      ·exfalso;linarith only[j1,q3]
      ·linarith only[o1,o2,y8,o9,av,uk,ez,boost0,boost1,q6,q5,j5,q2,q1,q0,f3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q1|⟨q1,q9⟩
    ·linarith only[o1,o2,t2,t3,o9,y5,av,ez,boost0,q6,q5,j5,j8,f1,f5,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (4) with q0|q0
     ·exfalso;linarith only[q6,q2,ve,q9,q0]
     ·linarith only[o1,o2,y6,o3,o9,y4,av,ez,boost0,q6,q5,j5,j8,f5,q1,q0]
  ·rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
    ·linarith only[o1,o2,o6,y8,h.q.hs,y5,uk,ez,kwz,boost0,boost1,q6,q5,j5,q1]
    ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·rcases h.zeros60 with ⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩
       ·exfalso;linarith only[q0,q3,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 r (8) with j3|j3
         ·linarith only[o1,o2,o6,o3,t2,t3,y5,boost0,q6,q5,j5,q2,q1,q0,q3,j3]
         ·linarith only[o1,o2,o6,o3,y5,ay,ez,boost0,q6,q5,j5,q2,q0,q3,j2,q7,j3]
        ·rcases step53 k (0) with j3|j3
         ·rcases step53 r (8) with g8|g8
          ·linarith only[o1,o2,o6,o3,t2,t3,y5,kz,boost0,q5,j5,q1,q0,q3,j3,g8]
          ·linarith only[o1,o2,o6,y9,t2,t3,y5,ut,ez,boost0,q6,q5,j5,q4,j3,g8]
         ·linarith only[o1,o2,o6,y8,o3,y5,boost0,q6,q5,j5,q2,q1,q0,q3,j3]
       ·linarith only[o1,o2,o6,y8,t2,t3,y5,uv,boost0,boost1,q6,q5,j5,q3,j2,j9,f2]
       ·linarith only[o1,o2,o6,y8,o3,o0,y5,y4,uk,boost0,q6,q5,j5,q3,j2,j9]
       ·linarith only[o1,o2,o6,y8,t2,t3,y5,y2,y4,uv,boost0,q6,q5,j5,q3,j2,j9]
       ·linarith only[o1,o2,o6,y8,t2,t3,av,rb,ez,boost0,boost1,q6,q5,j5,j2,j9,f2]
       ·linarith only[o1,o2,o6,y8,t2,t3,av,rb,ez,boost0,boost1,q6,q5,j5,j2,j9,f2]
      ·linarith only[o1,o2,o6,y8,o3,t2,t3,y5,un,boost1,q6,q5,j5,q2,q1,q3]
     ·rcases h.fix with q3|⟨q3,j7,f3⟩
      ·exfalso;linarith only[j1,q3]
      ·linarith only[o1,o2,o6,y8,av,uk,ez,boost0,boost1,q6,q5,j5,q2,q1,q0,f3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q1|⟨q1,q9⟩
    ·linarith only[o1,o2,o6,t2,t3,y5,ut,ez,boost0,q6,q5,j5,f1,f5,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (4) with q0|q0
     ·exfalso;linarith only[q6,q2,ve,q9,q0]
     ·linarith only[o1,o2,o6,y6,o3,y4,av,ez,boost0,q6,q5,j5,j8,f5,q1,q0]
  ·linarith only[o1,o2,o6,o3,t2,t3,o9,y5,uv,uk,ez,kwz,boost0,boost1,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y8:=h.q.he.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o6:=h.q.hX;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q6,q5⟩|⟨q6,q5,j5⟩|⟨q6,q5,j5⟩|⟨q6,q5⟩
  ·rcases hf with q2|q2
   ·linarith only[o1,o2,o6,y8,o3,h.q.hK,h.q.hs,o9,y4,um,av,hg,ie,boost0,boost1,q5,q2]
   ·linarith only[o1,o2,o6,y8,h.q.ha,t2,t3,o9,y5,y4,av,hg,ie,boost0,boost1,q6,q5,q2]
  ·rcases hf with q2|q2
   ·linarith only[o1,o2,o6,y8,h.q.ha,t2,t3,o9,y5,y4,uv,hg,ie,boost0,boost1,q6,j5,q2]
   ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[o1,o2,o6,h.q.he.1,o3,h.q.ha,t2,t3,o9,y5,av,hg,boost0,q5,j5,q2,q1,q0]
     ·linarith only[o1,o2,o6,h.q.he.1,t2,t3,o9,y5,y4,un,av,hg,ie,boost1,q5,j5,q2,q0]
    ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y5,av,hg,ie,boost0,q5,j5,q2,q9,f9]
  ·rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
   ·rcases hf with q1|q1
    ·linarith only[o1,o6,y8,h.q.hv.1,h.q.ha,t2,t3,o9,y4,uv,hg,ie,boost0,boost1,q6,q5,j5,q1]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[o1,o6,y8,o3,t2,t3,o9,y5,h.pay.pole.1,av,hg,ie,boost0,q6,q5,j5,q1,q0]
     ·linarith only[o1,o6,o3,h.q.hv.2,t2,t3,o9,y5,un,av,hg,ie,ef,boost1,q5,j5,q1,q0]
   ·rcases hf with q1|q1
    ·linarith only[o1,o6,y8,h.q.hs,t2,t3,o9,y4,av,hg,ie,boost0,boost1,q6,q5,j5,j8,q1]
    ·linarith only[o1,o6,y8,o3,o9,y5,av,hg,ie,boost0,q6,q5,j5,j8,f1,f5,q1]
  ·linarith only[o2,o6,y8,o3,o9,y5,y4,uv,av,cm,ie,gr,hw,boost0,boost1,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y8:=h.q.he.2;have o1:=h.q.hc;have o3:=h.q.hi;have o5:=h.q.ha;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o1,y8,o3,o5,t2,t3,o9,y5,av,hg,ie,hs,hL,boost0,boost1,lmu,xmu,wax1,q2]
    ·linarith only[o1,y8,h.q.hv.1,o5,t2,t3,o9,y4,uv,hg,ie,hk,boost0,boost1,lmu,xmu,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,y8,o5,t2,t3,o9,y5,y4,av,hg,ie,hs,boost0,boost1,xmu,wax0,wax1,wax3,q2]
    ·linarith only[o1,o5,t2,t3,o9,y5,y4,uv,hg,ie,hk,rv,boost0,boost1,xmu,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,h.q.he.1,o3,h.q.hv.2,o5,h.q.hs,o9,y5,av,hg,hs,boost0,boost1,lmu,xmu,wax1,wax3,q2]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·linarith only[o1,t2,t3,o9,y5,y4,uv,av,hg,ie,hk,boost0,boost1,lmu,xmu,wax0,wax3,q2,q1]
     ·have vr:=hv q1
      linarith only[o1,y8,o3,t2,t3,o9,y5,av,hg,ie,hk,boost0,lmu,xmu,wax0,wax3,q2,q9,f9]
   ·rcases nu with q2|q2
    ·linarith only[o1,y8,o3,o5,h.q.hK,o9,y4,av,ie,hs,rv,boost0,boost1,lmu,xmu,wax0,wax2,q2]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[o3,t2,t3,o9,y5,ur,cm,ie,hk,rv,boost0,j0,wax0,wax1,wax2,q1,q0]
      ·linarith only[y8,o3,t2,t3,o9,y5,re,un,cm,ie,hk,boost1,j0,wax0,wax1,wax2,q0]
     ·have vr:=hv q1
      linarith only[y8,o3,o9,y5,av,cm,ie,hk,boost0,j0,wax0,wax1,wax2,q9,q8,f9,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[y8,o5,t2,t3,o9,y5,y4,av,cm,ie,hs,hL,boost0,boost1,lmu,xmu,j0,y,q2]
   ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
    ·exfalso;linarith only[j0,q1]
    ·rcases nearDiv53 nuq with q0|⟨q0,j1⟩
     ·linarith only[o5,t2,t3,o9,y5,y4,uv,ie,hk,rv,boost0,boost1,lmu,xmu,j0,y,q2,q9,q0]
     ·linarith only[o3,t2,t3,o9,y5,uv,ur,ie,hk,rv,boost0,boost1,xmu,j0,y,q9,q0,j1]
    ·rcases nearDiv53 nuq with q0|⟨q0,j1⟩
     ·linarith only[y8,o3,t2,t3,o9,y5,uv,ie,hk,boost0,boost1,lmu,xmu,y,q2,q1,q9,q0]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[o3,t2,t3,o9,y5,ur,ie,hk,rv,boost0,xmu,y,q1,q9,q0,j1,q3,q4]
       ·linarith only[h.q.he.1,t2,t3,o9,y5,y4,h.oddLimit,un,av,yn,hk,rv,boost1,xmu,y,q1,q9,q0,j1,q4]
      ·have vr:=hv q3
       linarith only[o3,t2,t3,o9,y5,av,ie,hk,rv,boost0,xmu,y,q1,q9,q0,j1,j7,g1,vr]
    ·linarith only[h.q.he.1,t2,t3,o9,y5,y4,uv,av,cm,rb,hk,rv,boost0,boost1,lmu,xmu,y,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f6⟩|⟨j0,f6⟩|⟨j0,f6⟩
  ·specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o1,y6,o5,t2,t3,o9,y5,av,hg,ie,hw,high.eq,boost0,boost1,wax0,wax1,wax2,wax3]
   ·linarith only[o1,o2,y6,o5,t2,t3,o9,y5,av,hg,ie,hw,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[o1,o6,y6,o5,t2,t3,o9,y5,av,hg,ie,hw,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (14) with q0|q0
      ·rcases step53 r (28) with q3|q3
       ·linarith only[o1,o2,o6,y9,o5,t2,t3,o9,y5,av,hg,ie,high.eq,boost0,wax0,wax1,q1,q3]
       ·rcases h.uCases with q4|⟨q4,j2,j9,f2,y1⟩
        ·linarith only[o1,o2,o6,o3,t2,o9,y5,hg,la,high.eq,boost0,wax0,wax1,q2,q1,q0,q3,q4]
        ·linarith only[o1,o2,o6,y8,o0,t2,t3,o9,y5,av,hg,high.eq,boost0,boost1,wax0,wax1,q0,j9]
      ·rcases h.uCases with q3|⟨q3,j7,f3,f8,g1⟩
       ·linarith only[o2,o6,y6,o3,t2,t3,o9,y5,cm,boost0,j0,wax0,wax1,q2,q1,q0,q3]
       ·rcases step53 r (30) with q4|q4
        ·linarith only[o1,o2,o6,y6,o0,t2,t3,o9,y5,av,hg,high.eq,boost0,boost1,wax0,wax1,f3,q4]
        ·linarith only[o2,o6,y6,o3,t2,t3,o9,y5,uv,cm,boost0,j0,wax0,wax1,q1,j7,q4]
     ·rcases splitGap53 h.q.hp (by decide) (14) with q0|q0
      ·linarith only[o1,o2,o6,o5,t2,t3,o9,y5,un,av,hg,la,high.eq,boost1,wax0,wax1,q1,q0]
      ·linarith only[o2,o6,y8,o3,t2,t3,o9,y5,un,av,cm,ie,high.eq,boost1,wax0,wax1,q1,q0]
    ·rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
     ·exfalso;linarith only[y8,hg,high.eq,wax0,j8,f1,q1]
     ·linarith only[o1,o2,o6,y8,o3,o9,y5,ut,ie,high.eq,boost0,j0,wax0,wax1,j8,f5,q1]
   ·linarith only[o1,y8,o5,t2,t3,o9,y5,y4,av,hg,ie,high.eq,boost0,boost1,wax0,wax1,wax2,wax3]
   ·rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·rcases step53 r (22) with q0|q0
      ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
       ·exfalso;linarith only[y8,y9,o0,o5,t2,hg,la,high.eq,wax0,q3]
       ·exfalso;linarith only[y9,o5,t2,t3,hg,ie,high.eq,wax0,q0,q3]
      ·rcases h.uCases with q3|⟨q3,j7,f3,f8,g1⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
        ·linarith only[o2,o3,t2,t3,o9,y5,cm,la,high.eq,boost0,j0,wax1,wax2,q2,q1,q0,q3,q4]
        ·linarith only[o2,y6,o3,t2,t3,o9,y5,cm,boost0,j0,wax0,wax1,wax2,q2,q1,q3,q4]
       ·rcases step53 k (21) with q4|q4
        ·rcases step53 e (0) with q7|q7
         ·exfalso;linarith only[y9,t2,t3,hg,ie,high.eq,wax0,f3,q4,q7]
         ·linarith only[o1,o2,o0,t2,t3,o9,y5,av,hg,high.eq,boost0,boost1,wax0,wax1,wax2,f3,q4,q7]
        ·linarith only[o1,o2,y6,o3,o9,y5,av,cm,high.eq,boost0,boost1,wax0,wax1,wax2,q2,f3,q4]
     ·rcases step53 r (22) with q0|q0
      ·linarith only[o1,o2,y9,o5,t2,t3,o9,y5,un,hg,ie,high.eq,boost1,wax0,wax1,wax2,q1,q0]
      ·linarith only[o2,y6,o3,t2,t3,o9,y5,un,cm,boost1,j0,wax0,wax1,wax2,q2,q1,q0]
    ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
     ·exfalso;linarith only[y8,hg,high.eq,wax0,j8,f1,q1]
     ·linarith only[o2,o3,o9,y5,av,cm,ie,high.eq,boost0,j0,wax0,wax1,wax2,q2,j8,f5,q1]
   ·rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8,f9⟩|⟨q1,q9,j6,q8,f9⟩
     ·linarith only[o6,y6,y9,o9,ut,av,cm,ie,high.eq,high.w2,high.w5,boost1,j0,wax0,wax1,wax2,q9]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·rcases step53 p (53) with q3|q3
       ·exfalso;linarith only[y8,y9,o0,o5,lm,high.eq,wax0,q8,q0,q3]
       ·linarith only[o1,o6,y8,y9,o5,o9,av,hg,high.eq,high.w2,boost0,wax0,wax1,wax2,q1,q0,q3]
      ·linarith only[o6,y6,o3,o9,ut,cm,high.eq,boost0,j0,wax0,wax1,wax2,q2,q1,q9,q8,q0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·linarith only[o1,o6,y8,o5,o9,av,lm,high.eq,high.w2,boost0,wax0,wax1,wax2,q1,q9,q8,q0]
      ·linarith only[o6,o3,o9,ut,cm,lm,high.eq,boost0,j0,wax0,wax1,wax2,q2,q1,q9,q8,q0]
     ·linarith only[o6,y6,o9,ut,cm,ie,high.eq,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,q1,q8,f9]
     ·linarith only[o6,y6,o9,ut,cm,ie,high.eq,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,q1,q8,f9]
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8,f9⟩|⟨q1,q9,j6,q8,f9⟩
     ·exfalso;linarith only[f5,q1]
     ·linarith only[o6,o3,o9,av,cm,ie,high.eq,high.w2,boost0,j0,wax0,wax1,wax2,q2,j8,f5,q8]
     ·linarith only[o6,y8,o3,o9,av,cm,high.eq,high.w2,boost0,j0,wax0,wax1,wax2,q2,j8,f5,q8]
     ·exfalso;linarith only[ie,high.w2,q2,j8,q9]
     ·linarith only[o6,y6,t2,t3,o9,ut,cm,ie,high.w2,boost0,j0,wax0,wax1,wax2,q2,f5,q9,q8]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o2,o6,y6,o9,y5,y4,ut,uv,cm,high.eq,high.w2,high.w5,boost0,boost1,j0,wax0,wax1]
    ·linarith only[o2,o6,y6,t2,t3,o9,y5,y4,ut,cm,high.eq,high.w2,high.w5,boost0,boost1,j0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,o5,t2,t3,o9,y5,y4,av,ie,high.eq,high.w2,high.w5,boost0,boost1,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,o5,t2,t3,o9,y5,y4,av,ie,high.eq,high.w2,high.w5,boost0,boost1,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o3,o0,o5,t2,t3,o9,y5,av,high.eq,high.w5,boost0,boost1,j0,f6,y]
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
theorem F32Case73x102cAllb8m1u1:RulesB72 .f 32 ⟨3288617369579490662193751943841185504194723200,2707518421567395252294355281131289463217869152,-4280274126520916568284679417193801678199494752,720047889117587582545002470095494844274825776,1802915942915881494281141316916167549856580208,-2522963832033469076826143787011662394131405984,-192374664900911420780191662576440164400806672,0,509948726084945049716707401642387972298469346,2792223850573734451923730639294407763715055392,57906318308028911257069714466430788856201184,0,-1330439996343200125570493280735111286801888684,0,107795778905060364279351850577329844244707029,12871914064708761458758315396994423302333476,28688037950961079469227031074493621330535338⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o4:=h.q.hr;have o5:=h.q.ha;have o6:=h.q.hX;have o8:=h.limit;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o1,o3,y9,t1,y5,un,ezr,erz,boost0,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,j8⟩|q2
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩
    ·linarith only[o1,o2,o6,y6,t1,y5,re,ut,av,erz,hz.hw,boost0,boost1,t0,y0,q9]
    ·linarith only[o1,o2,o6,y6,t1,o8,ut,av,rb,ez,boost0,boost1,t0,y0,q2,q9]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o6,y6,o5,t1,o8,ut,ez,boost0,boost1,t0,y0,q2,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o4,t1,ezr,erz,boost0,t0,y0,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q0]
     ·linarith only[o1,o2,o6,y6,t1,o8,re,un,ezr,erz,boost0,t0,y0,q0,j1]
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,ut,erz,boost0,t0,y0,q1,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,o8,ezr,erz,boost0,t0,y0,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,o8,ezr,erz,boost0,t0,y0,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o6,y8,y9,o0,t1,o8,ut,boost0,boost1,t0,y0,q2,q8,q0]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.alignedZero73 q1 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,o4,t1,ezr,erz,boost0,t0,y0,q2,q8,q3,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,o8,ut,erz,boost0,t0,y0,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,y6,o4,t1,un,ezr,erz,boost0,t0,y0,q2,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,t1,o8,un,ezr,erz,boost0,t0,y0,q7,f7]
       ·linarith only[o1,o2,o6,y6,o4,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,o4,t1,ezr,erz,boost0,t0,y0,q2,q8,q3,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,hz.hw,boost0,t0,y0,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,o4,t1,ezr,erz,boost0,t0,y0,q2,q8,q3,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,hz.hw,boost0,t0,y0,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,o0,t1,av,erz,boost0,t0,y0,q2,q8,q0,j7,vr]
     ·linarith only[o1,o2,o6,y8,o0,o5,t1,ezr,erz,boost0,t0,y0,q2,q8,q0]
    ·linarith only[o1,o2,o6,y6,t1,re,ut,ez,ezr,erz,boost0,t0,y0,q1,j6,q8]
    ·rcases h.alignedZero73 q1 q9 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,o6,y6,o4,t1,ezr,erz,boost0,t0,y0,q2,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q3]
     ·rcases alignedPay with q3|⟨q3,j7⟩
      ·linarith only[o1,o2,o6,y9,o0,o4,t1,un,ezr,boost0,t0,y0,q2,q8,q3]
      ·linarith only[o1,o2,o6,y6,y9,t1,o8,un,ezr,erz,boost0,t0,y0,q3,j7]
     ·linarith only[o1,o2,o6,y6,y9,o0,t1,un,ezr,erz,boost0,t0,y0,q8,q0]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,o6,o4,t1,un,ezr,erz,boost0,t0,y0,q2,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,o6,o0,o4,t1,re,ezr,erz,boost0,t0,y0,q2,q8,q3]
      ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,o8,ezr,erz,boost0,t0,y0,q3]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.zero66 with q3|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[o1,o2,o6,y8,y9,o0,t3,o8,y5,ut,boost0,boost1,t0,y0,q2,q3]
      ·rcases h.alignedZero73 q1 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,o4,t1,ezr,erz,boost0,t0,y0,q2,q8,q0,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,t1,o8,ut,ez,ezr,erz,boost0,t0,y0,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,o4,t1,ezr,erz,boost0,t0,y0,q2,q8,q0,j2,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,o8,ezr,erz,boost0,t0,y0,f7]
       ·linarith only[o1,o2,o6,y6,o0,o4,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,o4,t1,ezr,erz,boost0,t0,y0,q2,q8,q0,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,t1,ezr,erz,hz.hw,boost0,t0,y0,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,t1,o8,re,ut,erz,boost0,t0,y0,q1,q0,q7]
      ·linarith only[o1,o2,o6,y8,o0,t1,ut,av,erz,boost0,boost1,t0,y0,q2,q8,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,t1,rb,ez,ezr,erz,boost0,boost1,t0,y0,q2,q8,j1,vr]
   ·linarith only[o1,o2,o6,y8,y9,o0,t1,o8,re,ezr,az,boost0,boost1,t0,y0,j8]
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩
    ·linarith only[o1,o2,o6,y8,y9,o0,t1,o8,re,ezr,az,boost0,boost1,t0,y0,q9]
    ·linarith only[o1,o2,o6,t1,t3,o8,y5,rb,ez,ezr,boost0,boost1,t0,y0,q2,q9]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o6,y6,t1,o8,rb,ez,ezr,erz,boost0,boost1,t0,y0,q2,q0]
     ·linarith only[o1,o2,o6,y6,y9,o4,t1,ut,erz,boost0,t0,y0,q1,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,o8,ut,erz,boost0,t0,y0,q1,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,o8,ezr,erz,boost0,t0,y0,j1]
     ·linarith only[o1,o2,o6,y6,o0,o4,t1,ut,ezr,erz,boost0,t0,y0,q1,j6,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,t1,o8,ezr,erz,boost0,t0,y0,q0]
     ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,hz.hw,boost0,t0,y0,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o6,t1,t3,o8,y5,rb,ez,ezr,boost0,boost1,t0,y0,q2,q0]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.alignedZero73 q1 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,y9,o4,t1,ezr,erz,boost0,t0,y0,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,y6,y9,t1,re,ezr,erz,boost0,t0,y0,j2,q7]
        ·linarith only[o1,o2,o6,y6,t1,o8,re,un,ezr,erz,boost0,t0,y0,q7,f7]
       ·linarith only[o1,o2,o6,y6,o4,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,t1,ezr,erz,hz.hw,boost0,t0,y0,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,hz.hw,boost0,t0,y0,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,t1,ezr,erz,hz.hw,boost0,t0,y0,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,boost0,t0,y0,q8,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,o0,t1,ezr,erz,boost0,t0,y0,q2,q8,q0,j7,vr]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[o1,o2,o6,y6,t1,h.oddLimit,ay,rb,ez,ezr,boost0,boost1,t0,y0,q2,q0,q3]
      ·linarith only[o1,o2,o6,y6,o5,t1,ut,rb,erz,boost0,t0,y0,q1,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o5,t1,ur,ezr,erz,boost0,t0,y0,q8,q0,j7]
      ·linarith only[o1,o2,o6,y6,o5,t1,av,ezr,erz,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o5,t1,av,ezr,erz,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o5,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q0,q3]
    ·linarith only[o1,o2,o6,y6,t1,re,ut,ez,ezr,erz,boost0,t0,y0,q1,j6,q8]
    ·rcases h.alignedZero73 q1 q9 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,o6,y6,y9,o4,t1,ezr,erz,boost0,t0,y0,q0,q3]
      ·linarith only[o1,o2,o6,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q3]
     ·rcases alignedPay with q3|⟨q3,j7⟩
      ·linarith only[o1,o2,o6,y6,y9,t1,un,ezr,erz,boost0,t0,y0,j1,q3]
      ·linarith only[o1,o2,o6,y6,y9,t1,o8,un,ezr,erz,boost0,t0,y0,q3,j7]
     ·linarith only[o1,o2,o6,y6,o0,o4,t1,ezr,erz,hz.hw,boost0,t0,y0,q8,q0]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,o6,y6,o4,t1,o8,ezr,erz,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,hz.hw,boost0,t0,y0,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,o6,y6,o4,t1,ezr,erz,hz.hw,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,hz.hw,boost0,t0,y0,q3]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,y9,o4,t1,ezr,erz,boost0,t0,y0,q3,q4]
       ·linarith only[o1,o2,o6,y6,y9,t1,o8,ut,ez,ezr,erz,boost0,t0,y0,q1,q4]
      ·rcases alignedPay with q4|⟨q4,j2⟩
       ·linarith only[o1,o2,o6,y6,y9,o4,t1,ezr,erz,boost0,t0,y0,j7,q4]
       ·linarith only[o1,o2,o6,y6,o4,t1,o8,un,ezr,erz,boost0,t0,y0,q4,j2]
      ·linarith only[o1,o2,o6,y6,o0,o4,t1,ezr,erz,hz.hw,boost0,t0,y0,q8,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o4,t1,o8,ezr,erz,boost0,t0,y0,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,hz.hw,boost0,t0,y0,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o4,t1,ezr,erz,hz.hw,boost0,t0,y0,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o4,t1,o8,ezr,erz,hz.hw,boost0,t0,y0,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,o3,o0,t1,ezr,boost0,t0,y0,q2,q8,j1,ve,vr]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
   ·rcases h.fix with q1|⟨q1,q9,j6⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
     ·linarith only[o1,o2,o6,y8,t1,y5,ut,uk,ez,kwz,boost0,boost1,tf,y0,q0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[o1,o2,o6,y8,t1,t3,y5,ut,rb,kwz,boost0,y0,q2,q1,q3]
      ·rcases h.zeros60 with ⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩
       ·exfalso;linarith only[q1,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 r (8) with j3|j3
         ·linarith only[o1,o2,o6,o3,t1,t3,y5,ut,boost0,y0,q2,q1,q0,q3,j3]
         ·linarith only[o1,o2,o6,y8,o3,t1,y5,ut,ay,boost0,y0,q2,q1,q3,j2,q7,j3]
        ·rcases step53 k (0) with j3|j3
         ·linarith only[o1,o2,o6,y6,o3,h.b0,t3,y5,ut,boost0,y0,q1,q0,q3,j3]
         ·linarith only[o1,o2,o6,y8,o3,t1,y5,ut,boost0,y0,q2,q1,q0,q3,j3]
       ·linarith only[o1,o2,o6,y8,h.b0,t3,y5,av,rb,boost0,boost1,tf,y0,j2,j9,f2]
       ·linarith only[o1,o2,o6,y6,o3,t1,y5,ut,ez,erz,boost0,tf,y0,q1,j2,j9]
       ·linarith only[o1,o2,o6,y8,h.q.hs,t3,y5,y4,av,boost0,tf,y0,q2,j2,j9]
       ·linarith only[o1,o2,o6,y8,h.b0,t3,av,rb,ez,boost0,boost1,tf,y0,j2,j9,f2]
       ·linarith only[o1,o2,o6,y8,h.b0,t3,av,rb,ez,boost0,boost1,tf,y0,j2,j9,f2]
    ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
      ·linarith only[o1,o2,o6,y8,t1,y5,av,uk,ez,kwz,boost0,boost1,tf,y0,j6,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q1,q0,q4]
       ·linarith only[o1,o2,o6,y8,t1,t3,y5,y4,un,kwz,az,boost1,y0,q2,q3,q4]
     ·rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
      ·linarith only[o1,o2,o6,y8,t1,y5,uk,ez,kwz,boost0,boost1,tf,y0,j6,f0,q3]
      ·linarith only[o1,o2,o6,y8,t1,uv,uk,ez,boost0,boost1,tf,y0,j6,q0,f0,q3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q1|⟨q1,q9⟩
    ·linarith only[o1,o2,o6,h.b0,t3,y5,y4,av,boost0,tf,y0,j8,f1,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (4) with q0|q0
     ·exfalso;linarith only[tf,q2,ve,q9,q0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[o1,o2,o6,t1,t3,y5,y4,av,kwz,boost0,y0,j8,ve,q9,q3]
      ·linarith only[o1,o2,o6,y6,o3,o0,t1,y4,av,boost0,y0,j8,q1,q0,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q6,q5⟩|⟨q6,q5⟩
  ·rcases more (by omega) with q2|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,ie,boost0,q6,q5,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.floor,uv,av,hg,ie,boost0,q6,q5,q2]
  ·rcases hf with q2|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.pay.floor,uv,av,hg,lf,boost0,boost1,q6,q5,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,av,ie,ef,her,boost0,q5,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have o0:=h.q.hv.2;have o1:=h.q.hc;have o3:=h.q.hi;have o5:=h.q.ha;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o1,y8,o5,t1,t3,y5,y4,av,hg,ie,hs,boost0,lmu,xmu,wax0,wax1,q2]
    ·linarith only[o1,y6,o3,o0,o5,h.q.hK,h.q.hs,t1,y4,um,hg,hX,boost0,lmu,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o5,t1,t3,y5,y4,av,hg,hs,rv,boost0,xmu,wax0,wax1,wax3,q2]
    ·linarith only[o1,y6,o3,o0,t1,t3,y4,ut,av,hg,hk,boost0,boost1,xmu,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o5,t1,t3,y5,y4,av,hg,hs,rv,boost0,lmu,xmu,wax0,wax3,q2]
    ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·linarith only[o1,y8,o0,t1,t3,y5,ut,hg,hk,boost0,lmu,xmu,wax0,wax3,q2,q1,q0]
      ·rcases step53 k (4) with q3|q3
       ·linarith only[o1,o0,t3,y5,um,uv,hg,hk,boost0,lmu,xmu,wax0,wax3,q2,q1,q3]
       ·linarith only[o1,y8,h.b0,t3,ut,av,hg,hs,boost0,boost1,lmu,xmu,wax0,wax3,q2,q1,j1,q3]
     ·rcases step53 k (5) with q0|q0
      ·linarith only[h.q.hv.1,h.b0,t3,y5,ut,cm,ie,hk,boost0,boost1,lmu,xmu,wax0,wax3,q2,q1,q0]
      ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
       ·rcases h.fix with q4|⟨q4,j2,j9⟩
        ·linarith only[o1,y6,o3,t1,y5,ut,hs,boost0,lmu,xmu,wax0,wax3,q2,q1,q0,q3,q4]
        ·linarith only[y8,o3,t3,uv,av,cm,ie,hk,boost0,boost1,lmu,xmu,wax0,wax3,q2,q1,q0,j9]
       ·have vr:=hv q3
        linarith only[o3,o0,t1,t3,y5,av,cm,ie,hk,boost0,j0,wax1,wax2,wax3,q1,j7]
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o3,h.q.hs,t1,t3,h.limit,y5,av,cm,hs,rv,boost0,lmu,xmu,wax2,q2]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·linarith only[o3,t1,t3,y5,ur,cm,ie,hk,rv,boost0,j0,wax0,wax1,wax2,q1]
     ·have vr:=hv q1
      linarith only[o3,t1,t3,y4,av,cm,ie,hk,rv,boost0,j0,wax0,wax1,wax2,q9,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[y6,o5,t1,t3,y5,y4,av,cm,hs,hL,rv,boost0,lmu,xmu,j0,y,q2]
   ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
    ·exfalso;linarith only[j0,q1]
    ·linarith only[y6,h.q.hv.1,o0,t1,t3,y4,uv,av,hk,rv,boost0,lmu,xmu,j0,y,q2,q9]
    ·rcases nearDiv53 nuq with q0|⟨q0,j1⟩
     ·linarith only[y6,o5,t1,t3,y5,y4,uv,hk,rv,boost0,lmu,xmu,y,q2,q1,q9,q0]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·linarith only[o3,t1,t3,y5,ur,ie,hk,rv,boost0,xmu,y,q1,q9,q0,j1,q3]
      ·have vr:=hv q3
       linarith only[o3,t1,t3,y4,av,ie,hk,rv,boost0,xmu,y,q1,q9,q0,j1,j7,vr]
    ·linarith only[y6,h.q.hv.1,o0,t1,t3,h.limit,y4,av,cm,hk,rv,boost0,lmu,xmu,y,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have t1:=h.bi;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f6⟩|⟨j0,f6⟩|⟨j0,f6⟩
  ·specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o1,y6,o5,t2,t3,y5,y4,av,hg,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[o1,o2,y6,o5,t2,t3,y5,y4,av,hg,hw,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[o1,o6,y8,o3,h.q.hK,t2,y5,av,hg,ie,la,high.eq,boost0,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q2|q2
    ·rcases step53 r (28) with q1|q1
     ·linarith only[o1,o2,o6,h.q.hv.1,o5,t2,t3,y5,av,hg,high.eq,boost0,wax0,wax1,q2,q1]
     ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
      ·linarith only[o1,o2,o6,o3,t2,y5,av,hg,la,high.eq,boost0,wax0,wax1,q2,q1,q0]
      ·exfalso;linarith only[y8,hg,high.eq,wax0,q2,j1,j4]
    ·linarith only[o2,o6,o3,t1,t3,y5,uv,av,cm,ie,high.eq,boost0,j0,wax0,wax1,q2]
   ·linarith only[o1,y6,o5,t2,t3,y5,y4,av,hg,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
    ·rcases step53 k (20) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·linarith only[o1,o2,h.q.hv.2,o5,t2,t3,y5,av,hg,la,high.eq,boost0,wax0,wax1,wax2,q0]
      ·linarith only[o2,h.q.hv.1,t2,t3,y5,av,cm,ie,high.eq,high.w5,boost0,wax0,wax1,wax2,q1,q0]
     ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
      ·rcases step53 r (22) with q3|q3
       ·exfalso;linarith only[o5,hg,high.eq,wax0,q1,q3]
       ·rcases h.uCases with q4|⟨q4,j2,j9,f2,y1⟩
        ·linarith only[o2,o3,t1,t3,y5,cm,la,high.eq,boost0,j0,wax1,wax2,q2,q0,q3,q4]
        ·linarith only[o1,o2,y8,t2,t3,y5,y4,av,hg,high.eq,boost0,wax0,wax1,wax2,q2,j9]
      ·exfalso;linarith only[y8,hg,high.eq,wax0,q2,j1,j4]
    ·linarith only[o2,o3,t1,t3,y5,uv,av,cm,ie,high.eq,boost0,j0,wax0,wax1,wax2,q2]
   ·rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8,f9⟩|⟨q1,q9,j6,q8,f9⟩
     ·linarith only[o6,y6,o5,t1,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,j0,wax0,wax1,wax2,q9]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·rcases step53 p (53) with q3|q3
       ·linarith only[o6,y8,h.q.hv.2,o5,t1,av,cm,lm,boost0,wax0,wax1,wax2,q9,q8,q0,q3]
       ·linarith only[o1,o6,t1,un,av,hg,lm,high.eq,high.w2,boost0,wax0,wax1,wax2,j6,q0,q3]
      ·linarith only[o6,y6,t1,ut,cm,ie,lm,high.eq,boost0,j0,wax0,wax1,wax2,q2,q1,q8,q0]
     ·linarith only[o6,y8,t1,ut,av,cm,lm,high.eq,boost0,j0,wax0,wax1,wax2,q2,q1,q9,q8]
     ·linarith only[o6,y6,o5,t1,ut,cm,ie,lm,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,q1,q8]
     ·linarith only[o6,y6,h.q.hv.1,o5,t1,ut,cm,ie,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,q1,q8]
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8,f9⟩|⟨q1,q9,j6,q8,f9⟩
     ·exfalso;linarith only[f5,q1]
     ·linarith only[o6,o3,t1,av,cm,ie,high.eq,high.w2,boost0,j0,wax0,wax1,wax2,q2,j8,q8]
     ·linarith only[o6,y8,o3,t1,av,cm,high.eq,high.w2,boost0,j0,wax0,wax1,wax2,q2,j8,q8]
     ·linarith only[o6,y6,t1,av,cm,ie,lm,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,q8,f9]
     ·linarith only[o6,y6,t1,av,cm,ie,lm,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,q8,f9]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o2,o6,y6,t1,y5,y4,ut,av,cm,lm,high.w2,high.w5,boost0,boost1,j0,wax0,y7]
    ·linarith only[o2,o6,y6,t1,y5,y4,ut,av,cm,lm,high.w2,high.w5,boost0,boost1,j0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,t3,y5,y4,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,t2,t3,y5,y4,av,ie,la,high.eq,high.w2,high.w5,boost0,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,h.q.hs,t3,y5,y4,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,f6,y]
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
theorem F32Case73x82cAllb8m0u1:RulesB72 .f 32 ⟨302010598874448928930171725126553942891435040,224783315121039717356218917007599706821613440,-306815421495652497876132764902714000469617280,58552139570094313621760485837463800965815804,153756862674200442472584460149470368698941572,-212309002244294756094344945986934169664757376,-13130663330447107987455021079494331056315780,0,47182466286452782680885587865425125876335702,222475219057418387458924611961759855685946240,4938726200661235346677529357762631445144576,14050493181391420738365173965767282816609904,-115053521492613953006624156739600577225609994,0,9104019420464828801287044240973008524595956,0,2621248127025154593382532659190284770907539⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o4:=h.q.hr;have o5:=h.q.ha;have o8:=h.limit;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o1,o3,t1,y5,y2,re,un,ezr,erz,boost0,t0,l0,y0]
  ·rcases h.noGPay with q2|⟨q2,j8⟩|q2
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩
    ·linarith only[o1,o2,o0,t1,y5,re,ut,av,erz,hz.hw,boost0,boost1,t0,y0,q9]
    ·linarith only[o1,o2,y6,t1,o8,ut,av,rb,ez,boost0,boost1,t0,y0,q2,q9]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o0,o5,t1,o8,ut,ez,boost0,boost1,t0,y0,q2,q8,q0]
     ·linarith only[o1,o2,y6,y9,o4,t1,y2,ezr,erz,boost0,t0,y0,q8,q0]
     ·linarith only[o1,o2,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q0]
     ·linarith only[o1,o2,y6,y9,t1,o8,y2,un,ezr,erz,boost0,t0,y0,q0,j1]
     ·linarith only[o1,o2,y6,y9,o0,o4,t1,ut,erz,boost0,t0,y0,q1,q8,q0]
     ·linarith only[o1,o2,y6,y9,o0,o4,t1,o8,ut,ezr,erz,boost0,t0,y0,q0]
     ·linarith only[o1,o2,y6,y9,o0,o4,t1,o8,ut,ezr,erz,boost0,t0,y0,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,y8,y9,o0,t1,o8,ut,boost0,boost1,t0,y0,q2,q8,q0]
     ·rcases h.alignedZero73 q1 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,y9,o4,t1,y2,ezr,erz,boost0,t0,y0,q2,q8,q3,q4]
       ·linarith only[o1,o2,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q4]
      ·rcases alignedPay with q4|⟨q4,j2⟩
       ·linarith only[o1,o2,y6,o4,t1,y2,un,ezr,erz,boost0,t0,y0,q2,q3,q4]
       ·linarith only[o1,o2,y6,y9,o0,o4,t1,o8,y2,ezr,erz,boost0,t0,y0,j2]
      ·linarith only[o1,o2,y6,y9,t1,re,ut,ezr,erz,boost0,t0,y0,q8,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o4,t1,y2,ezr,erz,boost0,t0,y0,q2,q8,q0,q3,q4]
       ·linarith only[o1,o2,y6,y9,o0,o4,t1,o8,y2,ezr,erz,boost0,t0,y0,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o4,t1,y2,ezr,erz,hz.hw,boost0,t0,y0,q2,q8,q3,q4]
       ·linarith only[o1,o2,y6,o3,o4,t1,o8,ut,ez,erz,boost0,t0,y0,q1,q4]
     ·linarith only[o1,o2,y8,o4,t1,ut,av,ez,erz,boost0,t0,y0,q2,q8,q0]
    ·linarith only[o1,o2,y9,o0,t1,ut,ezr,erz,boost0,t0,y0,q1,j6,q8]
    ·rcases h.alignedZero73 q1 q9 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,o4,t1,y2,ezr,erz,boost0,t0,y0,q2,q8,q0,q3]
      ·linarith only[o1,o2,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q3]
     ·rcases alignedPay with q3|⟨q3,j7⟩
      ·linarith only[o1,o2,o0,o4,t1,y2,re,un,ezr,boost0,t0,y0,q2,q8,q3]
      ·linarith only[o1,o2,y6,y9,t1,o8,y2,un,ezr,erz,boost0,t0,y0,q3,j7]
     ·linarith only[o1,o2,y6,o0,o4,t1,ut,erz,boost0,t0,y0,q2,q1,q8,q0]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,o0,t1,y2,re,un,ezr,boost0,t0,y0,q2,q8,q3]
      ·linarith only[o1,o2,y6,o0,t1,o8,re,ut,ezr,erz,boost0,t0,y0,q1,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,o4,t1,ut,ez,ezr,erz,boost0,t0,y0,q1,q0,q3]
      ·linarith only[o1,o2,y6,o3,o0,o4,t1,o8,ut,erz,boost0,t0,y0,q1,q3]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o4,t1,y2,rb,ezr,erz,boost0,t0,y0,q2,q8,q3,q4]
       ·linarith only[o1,o2,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q4]
      ·rcases alignedPay with q4|⟨q4,j2⟩
       ·linarith only[o1,o2,o4,t1,y2,re,un,ezr,az,boost0,t0,y0,q2,q8,q4]
       ·linarith only[o1,o2,y6,y9,t1,o8,y2,un,ezr,erz,boost0,t0,y0,q4,j2]
      ·linarith only[o1,o2,y6,y9,o0,t1,y2,re,ezr,erz,boost0,t0,y0,q8,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,y6,o3,t1,y2,re,un,ezr,boost0,t0,y0,q2,q8,q4]
       ·linarith only[o1,o2,y6,o0,t1,o8,re,ut,erz,boost0,t0,y0,q2,q1,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,y6,o4,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q3,q4]
       ·linarith only[o1,o2,y6,o3,o0,o4,t1,o8,ut,erz,boost0,t0,y0,q1,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,t1,t3,y2,av,ez,az,boost0,t0,y0,q2,q8,j1,vr]
   ·linarith only[o1,o2,o5,t1,o8,y5,ez,ezr,erz,hz.hw,boost0,boost1,t0,y0,j8]
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩
    ·linarith only[o1,o2,y6,o5,t1,y5,ez,ezr,erz,hz.hw,boost0,boost1,t0,y0,q9]
    ·linarith only[o1,o2,y8,o0,t1,o8,y2,rb,ezr,erz,boost0,t0,y0,q2,q9]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,t1,t3,o8,y4,rb,ez,ezr,boost0,boost1,t0,y0,q2,q0]
     ·linarith only[o1,o2,y6,y9,o4,t1,y2,ezr,erz,boost0,t0,y0,q8,q0]
     ·linarith only[o1,o2,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q0]
     ·linarith only[o1,o2,y6,o0,o4,t1,o8,y2,ezr,erz,boost0,t0,y0,q0,j1]
     ·linarith only[o1,o2,y6,o0,o4,t1,y5,ut,erz,boost0,t0,y0,q1,j6,q0]
     ·linarith only[o1,o2,y6,y9,o0,t1,o8,re,ut,ezr,erz,boost0,t0,y0,q0]
     ·linarith only[o1,o2,y6,o0,o4,t1,o8,ut,ezr,erz,hz.hw,boost0,t0,y0,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,y8,o3,o0,t1,o8,y2,y4,re,uv,boost0,t0,y0,q0]
     ·rcases h.alignedZero73 q1 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,y6,y9,o4,t1,ut,ezr,erz,boost0,t0,y0,q3,q4]
       ·linarith only[o1,o2,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q4]
      ·rcases alignedPay with q4|⟨q4,j2⟩
       ·linarith only[o1,o2,y6,y9,t1,y2,re,ezr,erz,boost0,t0,y0,j7,q4]
       ·linarith only[o1,o2,y6,t1,o8,y2,re,un,ezr,erz,boost0,t0,y0,q4,j2]
      ·linarith only[o1,o2,y6,o4,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,y6,o4,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q3,q4]
       ·linarith only[o1,o2,y6,o0,o4,t1,o8,ut,ezr,erz,hz.hw,boost0,t0,y0,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,y6,o4,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q3,q4]
       ·linarith only[o1,o2,y6,o0,o4,t1,o8,ut,ezr,erz,hz.hw,boost0,t0,y0,q4]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[o1,o2,y8,t1,y5,rb,ez,ezr,erz,boost0,t0,y0,q2,q0,q3]
      ·linarith only[o1,o2,y6,o3,y9,t1,ut,av,erz,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,o5,t1,y2,h.oddLimit,yn,ezr,erz,az,boost0,t0,y0,q8,q0,j7]
      ·linarith only[o1,o2,o0,o5,t1,y2,av,erz,boost0,t0,y0,j6,q8,q0,q3]
      ·linarith only[o1,o2,y6,o5,t1,y2,ezr,erz,az,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,y6,o5,t1,ut,ezr,erz,boost0,t0,y0,q1,q8,q0,q3]
    ·linarith only[o1,o2,y6,y9,t1,ut,ez,ezr,erz,boost0,t0,y0,q1,j6,q8]
    ·rcases h.alignedZero73 q1 q9 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,y9,o4,t1,ut,ezr,erz,boost0,t0,y0,q0,q3]
      ·linarith only[o1,o2,y6,y9,o0,o4,t1,o8,ut,erz,boost0,t0,y0,q1,q3]
     ·rcases alignedPay with q3|⟨q3,j7⟩
      ·linarith only[o1,o2,y6,y9,t1,y2,re,ezr,erz,boost0,t0,y0,j1,q3]
      ·linarith only[o1,o2,y6,y9,o0,t1,o8,re,ut,ezr,erz,boost0,t0,y0,j7]
     ·linarith only[o1,o2,y6,o0,o4,t1,ut,ezr,erz,hz.hw,boost0,t0,y0,q8,q0]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,y9,t1,y2,re,ezr,erz,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,y6,y9,o0,t1,o8,y2,re,ezr,erz,boost0,t0,y0,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,o4,t1,ut,ezr,erz,hz.hw,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,y6,o0,o4,t1,o8,y2,ezr,erz,hz.hw,boost0,t0,y0,q3]
    ·rcases h.alignedZero73 q1 q9 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,y9,o4,t1,ut,ezr,erz,boost0,t0,y0,q0,q3]
      ·linarith only[o1,o2,y6,y9,o0,t1,o8,ut,ezr,erz,boost0,t0,y0,q1,q3]
     ·rcases alignedPay with q3|⟨q3,j7⟩
      ·linarith only[o1,o2,y6,y9,t1,y2,re,ezr,erz,boost0,t0,y0,j1,q3]
      ·linarith only[o1,o2,y6,o0,t1,o8,re,ut,ezr,erz,boost0,t0,y0,q3,j7]
     ·linarith only[o1,o2,y6,o0,o4,t1,ut,ezr,erz,hz.hw,boost0,t0,y0,q8,q0]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,y9,t1,y2,un,ezr,erz,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,y6,y9,o0,o4,t1,o8,y2,ezr,erz,boost0,t0,y0,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[o1,o2,y6,o4,t1,ut,ezr,erz,hz.hw,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,y6,o0,o4,t1,o8,ut,ezr,erz,hz.hw,boost0,t0,y0,q3]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
   ·rcases h.fix with q1|⟨q1,q9,j6⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
     ·linarith only[o1,o2,y8,t1,y5,ut,uk,ez,kwz,boost0,tf,y0,q1,q0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[o1,o2,y8,o3,t1,t3,y5,ut,ez,kwz,boost0,y0,q1,q3]
      ·rcases h.zeros60 with ⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩
       ·exfalso;linarith only[q1,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 r (8) with j3|j3
         ·linarith only[o1,o2,o3,t1,t3,y5,ut,boost0,y0,q2,q1,q0,q3,j3]
         ·linarith only[o1,o2,y8,o3,t1,y5,ut,ay,boost0,y0,q2,q1,q3,j2,q7,j3]
        ·rcases step53 k (0) with j3|j3
         ·linarith only[o1,o2,y6,o3,t1,t3,y5,ut,boost0,y0,q1,q0,q3,j3]
         ·linarith only[o1,o2,y8,o3,t1,y5,ut,boost0,y0,q2,q1,q0,q3,j3]
       ·linarith only[o1,o2,y8,h.b0,t3,ut,av,rb,boost0,boost1,tf,y0,j2,j9,f2]
       ·linarith only[o1,o2,y8,o3,o0,t1,t3,y5,ut,boost0,tf,y0,q1,j2,j9]
       ·linarith only[o1,o2,y8,t1,t3,y5,y4,ut,uv,rb,boost0,tf,y0,j2,j9]
       ·linarith only[o1,o2,y8,t1,t3,y5,av,rb,ez,boost0,tf,y0,j2,j9,f2]
       ·linarith only[o1,o2,y8,o3,o0,t1,t3,um,ut,boost0,tf,y0,j2,j9,f2]
    ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
      ·linarith only[o1,o2,y8,t1,y5,av,uk,ez,kwz,boost0,boost1,tf,y0,j6,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q1,q0,q4]
       ·linarith only[o1,o2,o3,t1,t3,y5,un,av,ez,kwz,boost1,y0,j6,q3,q4]
     ·linarith only[o1,o2,y8,t1,uv,uk,ez,kwz,boost0,boost1,tf,y0,j6,q0,f0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q1|⟨q1,q9⟩
    ·linarith only[o1,o2,t1,t3,y5,y4,ut,av,boost0,tf,y0,f1,f5,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (4) with q0|q0
     ·exfalso;linarith only[tf,q2,ve,q9,q0]
     ·linarith only[o1,o2,o3,t1,y5,y2,av,kz,boost0,y0,q2,j8,ve,q9,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have o1:=h.q.hc;have o2:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q6,q5⟩|⟨q6,q5⟩
  ·rcases hf with q2|q2
   ·rcases more (by omega) with q1|q1
    ·linarith only[o1,o2,h.q.he.1,h.q.ha,h.q.hs,h.bi,h.so,y5,y2,y4,av,hg,boost0,q6,q5,q1]
    ·linarith only[o1,o2,h.q.he.2,h.bi,h.so,y5,y4,ut,av,hg,ie,boost0,boost1,q5,q2,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[o1,o2,h.q.he.1,h.q.ha,h.q.hs,h.bi,h.so,y5,y2,y4,av,hg,boost0,q6,q5,q1]
    ·linarith only[o1,o2,h.q.he.2,h.q.hv.1,h.bi,h.so,y2,y4,av,hg,ie,boost0,q6,q5,q2,q1]
  ·rcases hf with q2|q2
   ·linarith only[o1,o2,h.bi,h.so,y5,ut,uv,hg,ie,her,lf,boost0,q6,q5,q2]
   ·linarith only[o1,o2,h.q.ha,h.bi,y5,y2,y4,av,hg,ie,ef,her,hw,boost0,q5,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o3:=h.q.hi;have o5:=h.q.ha;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o5,t1,t3,y5,y2,y4,av,rb,hg,hs,boost0,lmu,wax0,wax1,q2]
    ·linarith only[o1,y6,y9,o0,o5,h.q.hK,h.q.hs,t1,y2,y4,uv,hg,boost0,lmu,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o5,t1,t3,y5,y2,y4,av,rb,hg,hs,boost0,wax0,wax1,wax3,q2]
    ·linarith only[o1,h.q.he.2,y9,t1,t3,y2,y4,um,av,hg,ie,hk,boost0,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o5,t1,t3,y5,y2,y4,av,rb,hg,hs,boost0,lmu,wax0,wax3,q2]
    ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·linarith only[o1,h.q.he.2,t1,t3,y5,ut,hg,ie,hk,boost0,lmu,wax0,wax3,q2,q1,q0]
      ·rcases step53 k (4) with q3|q3
       ·linarith only[o1,y9,o0,t3,y5,ut,hg,hk,boost0,boost1,lmu,wax0,wax3,q2,q1,q3]
       ·linarith only[o1,h.q.he.2,o0,t1,y5,um,av,hg,hk,boost0,lmu,wax0,wax3,q2,q1,j1,q3]
     ·rcases step53 k (5) with q0|q0
      ·linarith only[y9,h.b0,t3,y5,ut,cm,ie,hk,boost0,boost1,lmu,wax0,wax3,q2,q1,q0]
      ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
       ·rcases h.fix with q4|⟨q4,j2,j9⟩
        ·linarith only[o1,y6,o3,t1,y5,ut,hk,boost0,lmu,wax0,wax3,q2,q1,q0,q3,q4]
        ·linarith only[o3,t1,t3,uv,av,cm,ie,hk,boost0,boost1,lmu,wax0,wax3,q2,q1,q0,j9]
       ·have vr:=hv q3
        linarith only[o3,t1,t3,y5,ut,uv,cm,ie,hk,boost0,j0,wax1,wax3,q1,q3]
   ·linarith only[y6,o3,t1,y5,y2,ut,ur,cm,hk,hs,rv,boost0,j0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[h.q.hL,y6,y9,o0,o5,h.q.hK,t1,y2,y4,av,cm,hs,boost0,lmu,j0,y,q2]
   ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
    ·exfalso;linarith only[j0,q1]
    ·linarith only[y6,t1,t3,h.limit,y5,y4,ut,av,hk,rv,boost0,boost1,lmu,j0,y,q2,q9]
    ·rcases nearDiv53 nuq with q0|⟨q0,j1⟩
     ·linarith only[y6,t1,t3,y5,y4,ut,av,hk,rv,boost0,boost1,lmu,y,q2,q1,q9,q0]
     ·linarith only[o3,t1,t3,y5,ut,ur,ie,hk,rv,boost0,y,q2,q1,q9,q0,j1]
    ·linarith only[y6,t1,t3,y5,h.oddLimit,ut,yn,cm,rb,hk,rv,boost0,boost1,lmu,y,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f6⟩|⟨j0,f6⟩|⟨j0,f6⟩
  ·specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o1,y6,h.b0,t3,y5,y2,av,hg,la,lb,high.eq,high.w2,boost0,wax0,wax1,wax3]
   ·linarith only[o1,o2,y6,h.b0,y5,y4,ut,av,hg,la,high.eq,high.w2,boost0,boost1,wax0,wax2]
   ·linarith only[o1,y6,o3,o0,h.q.hs,y5,ut,av,hg,la,lb,high.eq,boost0,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q2|q2
    ·linarith only[o1,o2,o3,y9,o5,h.b0,y5,y2,av,hg,la,high.eq,boost0,wax0,wax1,q2]
    ·linarith only[o1,o2,y8,o3,t1,t3,y5,ut,av,cm,ie,high.eq,boost0,wax0,wax1,q2]
   ·linarith only[o1,y6,h.q.hs,t3,y5,y2,y4,av,hg,la,high.eq,high.w2,boost0,wax0,wax1,wax3]
   ·rcases step53 r (22) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·linarith only[o1,o2,y8,o5,h.b0,y5,y2,av,hg,lm,la,high.eq,boost0,wax0,wax2,q1]
     ·exfalso;linarith only[y9,o5,h.b0,t3,hg,ie,high.eq,wax0,q2,q1]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
       ·linarith only[o2,o3,t1,t3,y5,ut,cm,la,high.eq,boost0,wax0,wax2,q2,q1,q0,q3]
       ·linarith only[o2,y6,o3,o5,t1,t3,y5,y2,cm,high.eq,boost0,wax0,wax2,q1,q0,q3]
      ·linarith only[o1,o2,y6,o3,t1,t3,y5,ut,uv,hg,high.eq,boost0,boost1,wax0,wax2,f0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
      ·exfalso;linarith only[y8,hg,high.eq,wax0,q9,q8,q0]
      ·linarith only[o2,o3,t1,t3,y5,y2,av,cm,ie,high.eq,boost0,j0,wax2,q9,q8,q0]
   ·rcases h.mains60 high with ⟨q2,j8⟩|⟨q2,j8,f4,f1⟩|⟨q2,j8,f4,f1⟩|⟨q2,j8,f4,f1,f5⟩|⟨q2,j8,f4,f1,f5⟩
    ·linarith only[y6,o5,t1,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,j0,wax0,wax1,wax2,j8]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·rcases step53 p (53) with q0|q0
      ·exfalso;linarith only[y8,y9,o0,o5,high.w2,wax0,f1,q1,q0]
      ·linarith only[o1,y8,y9,o5,t1,ut,av,hg,high.eq,high.w2,boost0,wax0,wax1,wax2,q1,q0]
     ·linarith only[y6,t1,ut,cm,ie,lm,high.eq,high.w2,boost0,j0,wax0,wax1,wax2,q2,f1,q1]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·linarith only[y8,t1,ut,av,cm,lm,high.eq,boost0,j0,wax0,wax1,wax2,q2,j8,f1,q1]
     ·linarith only[y8,t1,y2,y4,av,cm,high.eq,high.w2,boost0,j0,wax0,wax1,wax2,f1,q1,q9]
    ·linarith only[y6,y9,o0,t1,y2,av,cm,lm,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,f1]
    ·linarith only[y6,y9,o0,t1,y2,av,cm,lm,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,f1]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o2,y6,t1,y5,y2,y4,ut,av,cm,lm,high.w2,high.w5,boost0,j0,wax0,y7]
    ·linarith only[o2,y6,t1,y5,y2,y4,ut,av,cm,lm,high.w2,high.w5,boost0,j0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y6,h.q.hs,y5,ut,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y6,h.q.hs,y5,y4,ut,av,la,high.eq,high.w2,high.w5,boost0,boost1,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y6,h.q.hs,y5,y4,ut,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,f6,y]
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
theorem F64Case73x108cAllb8m0u1:RulesB72 .f 64 ⟨24332046951658396740510750826423117879089472,24332046951658396740510750826423117879089472,-39162487189724716413545146326484261367600320,5764177270314458478060499533431480326778392,17727945795322082710364449503830621571129928,-23492123065636541188424949037262101897908320,-2057581671233907485244252214608462101437928,0,4464129481062023708277076860558987055818963,39162487189724716413545146326484261367600320,558382882072579399733842856467558273056448,0,-12183728032222425699499831730466938769908504,0,868805271520970485002372891275637956313752,330858559400479368442229234199845700423102,257197708931236855138788415425494994779473⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o4:=h.q.hr;have o5:=h.q.ha;have o6:=h.q.hX;have o7:=h.oddLimit;have o8:=h.limit;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o1,o3,y5,re,un,ezr,erz,boost0,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,j8⟩|q2
   ·linarith only[o1,o2,o6,y9,o0,y5,ut,av,ez,hz.hw,boost0,boost1,t0,y0,q2]
   ·linarith only[o1,o2,o6,o0,o8,y5,re,ut,erz,az,boost0,boost1,t0,y0,j8]
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩|⟨q1,q9,j6,q8⟩
    ·linarith only[o1,o2,o6,o0,o8,y5,re,ut,erz,az,boost0,boost1,t0,y0,q9]
    ·linarith only[o1,o2,o6,o5,o8,y5,uv,rb,ez,ezr,boost0,boost1,t0,y0,q9]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o6,t2,t3,o8,rb,ez,ezr,boost0,boost1,t0,y0,q2,q8,q0]
     ·linarith only[o1,o2,o6,y6,y9,o4,ut,ez,erz,boost0,t0,y0,q1,q8,q0]
     ·linarith only[o1,o2,o6,y6,o0,o4,o8,ut,erz,hz.hw,boost0,t0,y0,q1,q0]
     ·linarith only[o1,o2,o6,y6,o0,o8,re,ezr,erz,boost0,t0,y0,q0,j1]
     ·linarith only[o1,o2,o6,y6,o0,o4,ut,ezr,erz,boost0,t0,y0,q1,j6,q0]
     ·linarith only[o1,o2,o6,y6,y9,o0,o4,o8,ezr,erz,boost0,t0,y0,q0]
     ·linarith only[o1,o2,o6,y6,o0,o4,o8,ezr,erz,hz.hw,boost0,t0,y0,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·linarith only[o1,o2,o6,o5,o8,y5,uv,rb,ez,ezr,boost0,boost1,t0,y0,q0]
     ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
      ·rcases h.alignedZero73 q1 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,ut,erz,hz.hw,boost0,t0,y0,q1,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o8,ut,ezr,erz,boost0,t0,y0,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,y6,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,j2,q7]
        ·linarith only[o1,o2,o6,y6,o4,o8,un,ezr,erz,boost0,t0,y0,q7,f7]
       ·linarith only[o1,o2,o6,y6,o0,o4,ut,ezr,erz,boost0,t0,y0,q1,q8,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o8,ezr,erz,hz.hw,boost0,t0,y0,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,o8,ezr,erz,boost0,t0,y0,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o8,ezr,erz,hz.hw,boost0,t0,y0,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[o1,o2,o6,o3,o0,ezr,erz,boost0,t0,y0,q8,q0,j7,vr]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[o1,o2,o6,t2,t3,o7,ay,rb,ez,ezr,boost0,boost1,t0,y0,q2,q0,q3]
      ·linarith only[o1,o2,o6,y6,o4,o7,ut,yn,erz,boost0,t0,y0,q1,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o5,o7,yn,ezr,erz,boost0,t0,y0,q8,q0,j7]
      ·linarith only[o1,o2,o6,y6,o5,o7,yn,ezr,erz,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o5,av,ezr,erz,boost0,t0,y0,q8,q0,q3]
      ·linarith only[o1,o2,o6,y6,o5,av,ezr,erz,boost0,t0,y0,q8,q0,q3]
    ·linarith only[o1,o2,o6,o0,re,ut,ezr,erz,boost0,t0,y0,q1,j6,q8]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.neg hz with q3|⟨q3,j7⟩
      ·rcases h.alignedZero73 q1 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j2⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o8,ut,ez,ezr,erz,boost0,t0,y0,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f7⟩
        ·linarith only[o1,o2,o6,y6,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,j2,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o8,re,ezr,erz,boost0,t0,y0,f7]
       ·linarith only[o1,o2,o6,y6,o0,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,q4]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,un,ezr,erz,boost0,t0,y0,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,y9,o0,o4,o8,ezr,erz,boost0,t0,y0,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[o1,o2,o6,y6,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,q4,q7]
        ·linarith only[o1,o2,o6,y6,o0,o4,o8,ezr,erz,hz.hw,boost0,t0,y0,q7]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
       ·exfalso;linarith only[q1,q4]
       ·linarith only[o1,o2,o6,t2,t3,o8,y5,rb,ez,ezr,boost0,boost1,t0,y0,q2,q4]
       ·linarith only[o1,o2,o6,y6,o8,y5,o7,yn,ezr,erz,boost0,t0,y0,q3,q4]
       ·linarith only[o1,o2,o6,y6,o3,o8,o7,un,yn,ezr,boost0,t0,y0,q3,j2]
       ·linarith only[o1,o2,o6,y8,o5,o7,re,av,yn,boost0,t0,y0,q0,q3,q4]
       ·linarith only[o1,o2,o6,y6,o3,o8,o7,un,yn,ezr,boost0,t0,y0,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o4,o8,ezr,erz,boost0,t0,y0,q3,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,o3,o0,ezr,boost0,t0,y0,q2,q8,j1,ve,vr]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,y9,o0,o8,ut,ezr,erz,boost0,t0,y0,q1,q4]
      ·rcases alignedPay with q4|⟨q4,j2⟩
       ·linarith only[o1,o2,o6,y6,o4,o8,ezr,erz,boost0,t0,y0,q8,j7,q4]
       ·linarith only[o1,o2,o6,y6,y9,o0,o8,re,ezr,erz,boost0,t0,y0,j2]
      ·linarith only[o1,o2,o6,y6,o0,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o3,o4,ezr,erz,boost0,t0,y0,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,y9,o0,o4,o8,ezr,erz,boost0,t0,y0,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[o1,o2,o6,y6,o4,ezr,erz,hz.hw,boost0,t0,y0,q8,q3,q4]
       ·linarith only[o1,o2,o6,y6,o0,o4,o8,ezr,erz,hz.hw,boost0,t0,y0,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[o1,o2,o6,o3,o0,ezr,boost0,t0,y0,q2,q8,j1,ve,vr]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with q2|⟨q2,j8,f4,f1,f5,g4⟩
   ·rcases h.fix with q1|⟨q1,q9,j6⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
     ·linarith only[o1,o2,o6,y8,y5,ut,uk,ez,kwz,boost0,boost1,tf,y0,q0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[o1,o2,o6,y8,o5,t2,t3,y5,y4,uv,ez,kwz,boost0,y0,q3]
      ·rcases h.zeros60 with ⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩|⟨q4,j2,j9,f2⟩
       ·exfalso;linarith only[q1,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·linarith only[o1,o2,o6,o3,t2,t3,y5,ut,ay,boost0,y0,q2,q1,q0,q3,j2,q7]
        ·rcases step53 k (0) with j3|j3
         ·linarith only[o1,o2,o6,y6,t2,t3,y5,ut,boost0,y0,q2,q1,q0,q3,j3]
         ·linarith only[o1,o2,o6,y8,o3,y5,ut,boost0,y0,q2,q1,q0,q3,j3]
       ·linarith only[o1,o2,o6,y8,t2,t3,y5,y4,uv,boost0,tf,y0,j2,j9,f2]
       ·linarith only[o1,o2,o6,y8,o3,o0,h.q.hK,um,boost0,tf,y0,j2,j9,f2]
       ·linarith only[o1,o2,o6,y5,y4,uv,rb,ez,az,boost0,boost1,tf,y0,j2,j9]
       ·linarith only[o1,o2,o6,y8,t2,t3,av,rb,ez,boost0,boost1,tf,y0,j2,j9,f2]
       ·linarith only[o1,o2,o6,y8,h.q.hs,t2,t3,av,ez,boost0,tf,y0,j2,j9,f2]
    ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
      ·linarith only[o1,o2,o6,y8,y5,av,uk,ez,kwz,boost0,boost1,tf,y0,j6,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q1,q0,q4]
       ·linarith only[o1,o2,o6,o3,t2,t3,y5,un,av,ez,kwz,boost1,y0,j6,q3,q4]
     ·linarith only[o1,o2,o6,y5,uv,uk,ez,kwz,boost0,boost1,tf,y0,j6,q0,f0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q1|⟨q1,q9⟩
    ·linarith only[o1,o2,o6,o0,t2,t3,y5,av,boost0,tf,y0,j8,f1,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (8) with q0|q0
     ·exfalso;linarith only[tf,q2,ve,q9,q0]
     ·linarith only[o1,o2,o6,o3,o0,y5,av,kz,boost0,y0,j8,ve,q9,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pos;have o1:=h.q.hc;have o2:=h.q.hL;have o6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q6,q5⟩|⟨q6,q5⟩
  ·rcases hf with q2|q2
   ·rcases more (by omega) with q1|q1
    ·linarith only[o1,o2,o6,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,h.pay.floor,uv,hg,ie,boost0,q5,q2,q1]
    ·linarith only[o1,o2,o6,h.q.hs,h.b0,h.so,y5,uv,hg,ie,lf,boost0,boost1,q6,q5,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[o1,o2,o6,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,y5,um,hg,boost0,q6,q5,q1]
    ·linarith only[o1,o2,o6,h.q.hs,h.b0,h.so,y5,uv,hg,ie,lf,boost0,boost1,q6,q5,q1]
  ·linarith only[o1,o2,o6,h.q.he.1,h.b0,h.so,y5,h.pay.floor,uv,av,hg,ie,gr,boost0,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o5:=h.q.ha;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o5,t2,t3,y5,av,rb,hg,ie,hs,hL,hX,boost0,boost1,wax0,wax1,q2]
    ·linarith only[o1,y6,h.q.hi,o0,o5,h.q.hK,h.q.hs,y4,uv,hg,hX,boost0,lmu,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o5,t2,t3,y5,av,rb,hg,ie,hs,boost0,boost1,xmu,wax0,wax1,wax3,q2]
    ·linarith only[o1,y6,o5,t2,t3,y5,y4,uv,hg,hk,rv,boost0,xmu,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o1,y6,o5,t2,t3,y5,av,rb,hg,ie,hs,boost0,boost1,lmu,xmu,wax0,wax3,q2]
    ·linarith only[o1,y6,t2,t3,y5,y4,uv,av,hg,ie,hk,boost0,lmu,xmu,wax0,wax3,q2]
   ·linarith only[y6,h.q.hi,t2,t3,y5,ur,cm,ie,hk,rv,boost0,j0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[y6,h.q.hi,o0,o5,h.q.hs,y5,av,cm,rb,hs,boost0,boost1,lmu,xmu,j0,y,q2]
   ·rcases nearDiv53 nuq with q1|⟨q1,q9⟩
    ·linarith only[y6,o5,t2,t3,y5,y4,uv,cm,hk,rv,boost0,lmu,xmu,j0,y,q2,q1]
    ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
     ·exfalso;linarith only[j0,q0]
     ·linarith only[y6,o0,t2,t3,h.limit,y5,y4,av,hk,rv,boost0,xmu,j0,y,q1,q9,j1]
     ·linarith only[h.q.hi,h.q.hs,t2,t3,y5,uk,ur,ie,rv,boost0,xmu,y,q1,q9,q0,j1]
     ·linarith only[y6,o0,t2,t3,h.limit,y5,y4,av,cm,hk,rv,boost0,xmu,y,q1,q9,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f6⟩|⟨j0,f6⟩|⟨j0,f6⟩
  ·specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o1,y6,t2,t3,y5,av,hg,ie,la,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[o1,o2,y6,t2,t3,y5,av,hg,ie,la,hw,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[o1,o6,y6,t2,t3,y5,y4,av,hg,ie,la,high.eq,boost0,wax0,wax1,wax2]
   ·rcases step53 r (57) with q2|q2
    ·linarith only[o1,o2,o6,y9,o5,t2,t3,y5,av,hg,ie,high.eq,boost0,wax0,wax1,q2]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·rcases h.uCases with q0|⟨q0,j1,f0,j4,g0⟩
      ·rcases step53 k (35) with q3|q3
       ·linarith only[o1,o2,o6,y9,t2,t3,y5,av,cm,ie,high.eq,boost0,wax0,wax1,q2,q3]
       ·linarith only[o2,o6,y6,o3,y5,cm,boost0,j0,wax0,wax1,q2,q1,q0,q3]
      ·linarith only[o1,o2,o6,y6,o3,t2,t3,y5,av,hg,ie,high.eq,boost0,wax0,wax1,f0]
     ·linarith only[o1,o2,o6,y8,o3,y5,un,av,hg,ie,high.eq,boost0,wax0,wax1,q8]
   ·linarith only[o1,y6,o5,t2,t3,y5,y4,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q2|q2
    ·rcases step53 r (44) with q1|q1
     ·linarith only[o1,o2,y9,o5,t2,t3,y5,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,q1]
     ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
      ·rcases h.uCases with q3|⟨q3,j7,f3,f8,g1⟩
       ·linarith only[o1,o2,o3,t2,y5,cm,la,high.eq,boost0,wax0,wax1,wax2,q2,q1,q0,q3]
       ·linarith only[o1,o2,t2,t3,y5,av,hg,ie,lm,high.eq,boost0,wax0,wax1,wax2,q2,f3]
      ·exfalso;linarith only[y8,hg,high.eq,wax0,q2,j1,j4]
    ·rcases h.uCases with q1|⟨q1,q9,j6,q8,f9⟩
     ·linarith only[o2,y6,o3,t2,t3,y5,cm,ie,boost0,j0,wax0,wax1,wax2,q2,q1]
     ·rcases step53 r (46) with q0|q0
      ·linarith only[o1,o2,y9,t2,t3,y5,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,j6,q0]
      ·linarith only[o2,y6,o3,t2,t3,y5,uv,cm,ie,boost0,j0,wax0,wax1,wax2,q0]
   ·rcases h.mains60 high with ⟨q2,j8⟩|⟨q2,j8,f4,f1⟩|⟨q2,j8,f4,f1⟩|⟨q2,j8,f4,f1,f5⟩|⟨q2,j8,f4,f1,f5⟩
    ·linarith only[o6,y6,o5,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,j0,wax0,wax1,wax2,j8]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·rcases step53 r (42) with q0|q0
      ·exfalso;linarith only[y8,o5,hg,high.eq,j8,q0]
      ·rcases h.vCases with q3|⟨q3,j7,f3,f8,g1,g3⟩
       ·rcases step53 p (158) with q4|q4
        ·exfalso;linarith only[y8,y9,ie,high.eq,j0,wax0,j8,f1,q1,q4]
        ·rcases step53 k (53) with q7|q7
         ·linarith only[o6,ut,cm,high.eq,boost0,j0,wax0,wax1,wax2,q2,f4,q1,q0,q3,q4,q7]
         ·linarith only[o1,o6,y8,o3,un,av,hg,high.eq,boost0,wax0,wax1,wax2,f1,q1,q7]
       ·linarith only[o1,o6,y8,h.q.hv.2,av,high.eq,high.w2,boost0,wax0,wax1,wax2,f1,q1,q3,j7]
     ·rcases h.vCases with q0|⟨q0,j1,f0,j4,g0,g2⟩
      ·rcases h.highCash64 high with ⟨q3,j7⟩|q3|⟨q3,j7,f3,f8⟩|⟨q3,j7,f3,f8⟩
       ·linarith only[o6,o3,o5,av,cm,high.eq,high.w2,high.w5,boost0,boost1,j0,wax0,wax1,wax2,j8,j7]
       ·linarith only[o6,y6,o3,ut,cm,ie,high.eq,boost0,j0,wax0,wax1,wax2,q2,f1,q1,q3]
       ·linarith only[o6,y6,o3,ut,cm,high.eq,boost0,j0,wax0,wax1,wax2,q2,j8,q0,j7,f8]
       ·linarith only[o6,o3,ut,cm,high.eq,boost0,j0,wax0,wax1,wax2,q2,j8,q1,q0,f3,f8]
      ·linarith only[o6,o3,av,cm,ie,high.eq,boost0,j0,wax0,wax1,wax2,f1,q1,q0,j1]
    ·rcases h.vCases with q1|⟨q1,q9,j6,q8,f9,g5⟩
     ·rcases step53 k (53) with q0|q0
      ·exfalso;linarith only[y8,lm,high.eq,j0,wax0,j8,q1,q0]
      ·linarith only[o1,o6,y8,o3,ut,high.eq,high.w2,boost0,wax0,wax1,wax2,q2,f4,f1,q1,q0]
     ·linarith only[o6,o3,av,cm,high.eq,high.w2,boost0,j0,wax0,wax1,wax2,f4,f1,q1,q9]
    ·linarith only[o6,y6,av,cm,ie,lm,high.w2,high.w5,boost0,j0,wax0,wax1,wax2,f1,f5]
    ·linarith only[o6,y6,o3,h.q.hv.2,h.q.hs,av,cm,lm,high.eq,boost0,j0,wax0,wax1,wax2,f1]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o2,o6,y6,y5,y4,ut,av,cm,high.eq,high.w2,high.w5,boost0,boost1,j0,wax0,y7]
    ·linarith only[o2,o6,y6,y5,y4,ut,av,cm,lm,high.w2,high.w5,boost0,boost1,j0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o5,t2,t3,y5,y4,av,high.eq,high.w2,high.w5,boost0,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o5,t2,t3,y5,y4,av,high.eq,high.w2,high.w5,boost0,j0,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o5,h.q.hs,t2,y4,av,ie,la,high.eq,high.w5,boost0,j0,f6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
