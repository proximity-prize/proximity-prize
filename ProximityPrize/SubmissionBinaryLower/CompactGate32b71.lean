import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.PriceLive1x89q3N70
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LocalG32At32x65
import ProximityPrize.SubmissionBinaryLower.PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false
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
theorem pay71Shared32x156167:MixRules62 .skip 32 ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have g9:=h.pay.floor;have y0:=h.pay.pos;have y1:=h.q.he.1;have y3:=h.q.hv.1;have y4:=h.q.hv.2;have y5:=h.q.hc;have y6:=h.q.hL;have y9:=h.q.hr;have o1:=h.q.hX;have o3:=h.limit;have o4:=h.cz;have o5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,f0,f9⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·linarith only[y5,h.q.hi,o5,h.so,o4,y0,g7,un,ue,yn,ezr,erz,q3,q4,f0,f9]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,q6⟩|⟨q0,q8,j1,q6⟩|⟨q0,q8,j1,q6⟩|⟨q0,q8,j1,q6⟩|⟨q0,q8,j1,q6⟩
    ·rcases h.cash67 with q1|⟨q1,j4⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,y0,av,yn,ezr,erz,q3,q4,q5,j4]
    ·linarith only[y5,y6,o1,y3,y4,h.so,o4,o3,y0,ut,ay,ez,q3,q4,q5,q0,q8]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j4⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q8,q1]
     ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,ut,yn,erz,q3,q4,q0,j1,q6,q1]
     ·rcases step53 a (10) with q2|q2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q7|q7
       ·rcases step53 r (3) with q9|q9
        ·rcases splitGap53 h.q.hp (by decide) (1) with j6|j6
         ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,o3,ut,ay,erz,q3,q4,q0,q1,j6]
         ·exfalso;linarith only[y1,q9,j6]
        ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,ut,ay,erz,q3,q4,q0,q1,q7,q9]
       ·linarith only[y5,y6,o1,y1,y3,o5,o4,h.oddLimit,ut,ez,erz,q3,q4,q0,q1,q2,q7]
      ·linarith only[y5,y6,o1,y1,y3,o5,o4,o3,y0,ut,ay,erz,q3,q4,q0,q1,q2]
     ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,o3,g7,un,ay,ezr,erz,q3,q4,q1]
     ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,ut,yn,erz,q3,q4,q0,j1,q1]
     ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q1]
     ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q8,q1]
     ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q8,q2]
      ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,ezr,erz,q3,q4,q5,q0,q6,q1,q2]
      ·linarith only[y5,y6,o1,y1,y4,o5,o4,o3,ut,ay,erz,hz.hw,q3,q4,q0,q6,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,j7]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,ut,ay,erz,q3,q4,q0,q6,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q2]
     ·linarith only[y5,y6,o1,y4,o5,o4,ut,ay,ez,erz,q3,q4,q5,q0,j1,q6,q1]
    ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,ut,yn,ez,erz,q3,q4,q0,j1,q6]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q8,q1]
     ·rcases h.vCases with q2|⟨q2,j7,g0,g1,g2,g3⟩
      ·rcases h.alignedZero73 q0 q8 with ⟨q7,alignedPay⟩|⟨⟨q7,f2⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,erz,q3,q4,q5,q0,q6,q1,q2,q9]
        ·linarith only[y5,y6,o1,y1,y3,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q6,q9]
       ·rcases alignedPay with q9|⟨q9,f6⟩
        ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,erz,q3,q4,q5,q0,q6,q1,q2,q9]
        ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,f6]
       ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,ut,ay,ez,erz,q3,q4,q0,q6,q7]
       ·rcases alignedPay with q9|q9
        ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,erz,q3,q4,q5,q0,q6,q1,q2,q9]
        ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q9]
       ·rcases alignedPay with q9|q9
        ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,erz,q3,q4,q5,q0,q6,q1,q2,q9]
        ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q9]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
       exfalso;linarith only[y1,y4,q3,q5,j1,q2,vr,vw]
     ·linarith only[y5,y6,o1,y4,o5,o4,ut,ay,ez,erz,q3,q4,q5,q0,j1,q6,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q8,q1]
     ·rcases h.vCases with q2|⟨q2,j7,g0,g1,g2,g3⟩
      ·rcases h.alignedZero73 q0 q8 with ⟨q7,alignedPay⟩|⟨⟨q7,f2⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,erz,q3,q4,q5,q0,q6,q1,q2,q9]
        ·linarith only[y5,y6,o1,y1,y3,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q6,q9]
       ·rcases alignedPay with q9|⟨q9,f6⟩
        ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,erz,q3,q4,q5,q0,q6,q1,q2,q9]
        ·linarith only[y5,y6,o1,y9,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q1,q2,q9]
       ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,ut,ay,ez,erz,q3,q4,q0,q6,q7]
       ·rcases alignedPay with q9|q9
        ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,erz,q3,q4,q5,q0,q6,q1,q2,q9]
        ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q9]
       ·rcases alignedPay with q9|q9
        ·linarith only[y5,y6,o1,y9,o5,o4,ut,yn,erz,q3,q4,q5,q0,q6,q1,q2,q9]
        ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q9]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
       exfalso;linarith only[y1,y4,q3,q5,j1,q2,vr,vw]
     ·linarith only[y5,y6,o1,y4,o5,o4,ut,ay,ez,erz,q3,q4,q5,q0,j1,q6,q1]
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exfalso;linarith only[q5,q0]
    ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,y0,g9,av,yn,ezr,erz,q3,q4,q8]
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,q6⟩|⟨q0,q8,j1,q6⟩|⟨q0,q8,j1,q6⟩|⟨q0,q8,j1,q6⟩|⟨q0,q8,j1,q6⟩
    ·rcases h.cash67 with q1|⟨q1,j4⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,av,yn,ezr,erz,az,q3,q4,q5,j4]
    ·linarith only[y5,y6,o1,h.q.hi,o5,o4,o3,g7,un,uv,ay,ez,ezr,q3,q4,q5,q8]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j4⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q8,q1]
     ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,ut,yn,erz,q3,q4,q0,j1,q6,q1]
     ·rcases step53 a (10) with q2|q2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q7|q7
       ·rcases step53 r (3) with q9|q9
        ·rcases splitGap53 h.q.hp (by decide) (1) with j6|j6
         ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,o3,ut,ay,erz,q3,q4,q0,q1,j6]
         ·exfalso;linarith only[y1,q9,j6]
        ·linarith only[y5,y6,o1,y1,y3,o5,o4,ut,ay,ez,erz,q3,q4,q0,q1,q7,q9]
       ·linarith only[y5,y6,o1,y1,y3,o5,o4,o3,ut,ez,erz,q3,q4,q0,q1,q2,q7]
      ·linarith only[y5,y6,o1,y1,y3,o5,o4,o3,y0,ut,ay,erz,q3,q4,q0,q1,q2]
     ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,o3,g7,un,ay,ezr,erz,q3,q4,q1]
     ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,ut,yn,erz,q3,q4,q0,j1,q1]
     ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q1]
     ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q8,q1]
     ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
      ·exfalso;linarith only[q0,q2]
      ·exfalso;linarith only[q8,q2]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[q8,q7]
       ·linarith only[y5,y6,o1,y1,y9,o5,o4,ut,yn,erz,hz.hw,q3,q4,q0,q6,q2,q7]
       ·linarith only[y5,y6,o1,y3,y9,o5,o4,ut,yn,erz,q3,q4,q0,q6,q1,q2,f2]
       ·linarith only[y5,y6,o1,y3,y9,o5,o4,ut,yn,erz,q3,q4,q0,q6,q1,q2,q7]
       ·linarith only[y5,y6,o1,y3,y9,o5,o4,ut,yn,erz,q3,q4,q0,q6,q1,q2,q7]
       ·linarith only[y5,y6,o1,y3,y9,o5,o4,ut,yn,erz,q3,q4,q0,q6,q1,q2,q7]
      ·linarith only[y5,y6,o1,y1,y4,o5,o4,o3,ut,ay,erz,hz.hw,q3,q4,q0,q6,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,j7]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,ut,ay,erz,q3,q4,q0,q6,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q2]
     ·linarith only[y5,y6,o1,h.q.he.2,h.q.hi,y3,o5,o4,g7,un,ay,ezr,erz,q3,q4,q6,q1]
    ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,ut,yn,ez,erz,q3,q4,q0,j1,q6]
    ·rcases h.alignedZero73 q0 q8 with ⟨q1,alignedPay⟩|⟨⟨q1,j4⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q2|q2
      ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,ut,yn,erz,q3,q4,q0,q6,q1,q2]
      ·linarith only[y5,y6,o1,y1,y3,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q6,q2]
     ·rcases alignedPay with q2|⟨q2,j7⟩
      ·linarith only[y5,y6,o1,y3,y9,o5,o4,ut,yn,ezr,erz,q3,q4,q0,q1,j4,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,o3,g7,un,ay,ezr,erz,q3,q4,q2]
     ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,g7,ut,ay,ezr,erz,q3,q4,q6,q1]
     ·rcases alignedPay with q2|q2
      ·linarith only[y5,y6,o1,y3,y9,o5,o4,re,ut,yn,erz,q3,q4,q0,q6,q1,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,o3,g7,ut,ay,ezr,erz,q3,q4,q2]
     ·rcases alignedPay with q2|q2
      ·linarith only[y5,y6,o1,y3,y9,o5,o4,re,ut,yn,erz,q3,q4,q0,q6,q1,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q2]
    ·rcases h.alignedZero73 q0 q8 with ⟨q1,alignedPay⟩|⟨⟨q1,j4⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q2|q2
      ·linarith only[y5,y6,o1,y1,y3,y9,o5,o4,ut,yn,erz,q3,q4,q0,q6,q1,q2]
      ·linarith only[y5,y6,o1,y1,y3,o5,o4,o3,ut,ay,ez,erz,q3,q4,q0,q6,q2]
     ·rcases alignedPay with q2|⟨q2,j7⟩
      ·linarith only[y5,y6,o1,y3,y9,o5,o4,ut,yn,ezr,erz,q3,q4,q0,q6,j4,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,o3,g7,un,ay,ezr,erz,q3,q4,q2]
     ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,g7,ut,ay,ezr,erz,q3,q4,q6,q1]
     ·rcases alignedPay with q2|q2
      ·linarith only[y5,y6,o1,y3,y9,o5,o4,re,ut,yn,erz,q3,q4,q0,q6,q1,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,o3,g7,ut,ay,ezr,erz,q3,q4,q2]
     ·rcases alignedPay with q2|q2
      ·linarith only[y5,y6,o1,y3,y9,o5,o4,re,ut,yn,erz,q3,q4,q0,q6,q1,q2]
      ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,o3,ut,ay,erz,q3,q4,q0,q2]
  ·rcases h.fix with q5|⟨q5,j2,j5⟩
   ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
    ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,y0,ut,ay,erz,az,q3,q4,q5,q0]
    ·exfalso;linarith only[q5,q0]
    ·linarith only[y5,y6,o1,y1,y3,y4,h.q.ha,o5,o4,ut,yn,erz,az,q3,q4,q5,q0]
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exfalso;linarith only[q5,q0]
    ·linarith only[y5,y6,o1,y1,y3,y4,y9,o5,o4,g9,av,yn,ezr,erz,q3,q4,q8]
  ·rcases h.fix with q5|⟨q5,j2,j5⟩
   ·linarith only[y5,y6,o1,y1,y3,y4,o5,o4,g9,ut,ay,rb,erz,az,q3,q4,q5]
   ·linarith only[y5,y6,o1,y1,y3,y4,y9,h.q.ha,o5,o4,g9,yn,ezr,erz,q3,q4,j5]
  ·linarith only[y5,y6,o1,h.q.he.2,h.q.hi,o5,h.so,o4,y0,ut,uk,yn,ez,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y0:=h.pay.pos;have y4:=h.q.hv.2;have y6:=h.q.hL;have y8:=h.q.hi;have o1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,f0⟩|⟨q3,q4,f0⟩|⟨q3,q4⟩
  ·rcases hf with q5|q5
   ·linarith only[y6,o1,h.q.he.2,y8,y4,h.bi,h.so,h.cz,y0,g7,uv,uk,yn,cm,hg,q4,q5]
   ·linarith only[y6,o1,h.q.he.2,y8,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y0,g7,av,yn,cm,hg,q3,q4,q5]
  ·rcases h.far1 hg more q3 with q5|q5
   ·linarith only[y6,y8,h.b0,h.so,h.cz,y0,ut,uv,av,ay,cm,hg,ie,gr,her,q3,q4,q5]
   ·linarith only[y6,o1,h.q.he.2,y8,y4,h.b0,h.so,h.cz,y0,g7,uv,yn,cm,gr,q3,q4,q5]
  ·linarith only[y6,o1,y8,h.bi,h.cz,y0,ut,uv,av,ay,cm,hg,ie,ef,gr,her,q3,f0]
  ·linarith only[y6,o1,y8,y4,h.bi,h.cz,g7,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,q3,f0]
  ·linarith only[y6,o1,y8,y4,h.bi,h.cz,g7,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y0:=h.pay.pos;have y2:=h.q.he.2;have y3:=h.q.hv.1;have y5:=h.q.hc;have y8:=h.q.hi;have o4:=h.cz;have o7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[y5,y2,y8,y3,h.q.ha,o7,o4,y0,g7,av,yn,hg,hk,hs,hL,hX,wax0,wax1,q5]
    ·linarith only[y5,y2,y8,h.bi,o7,o4,y0,g7,un,uv,yn,hg,hs,hL,hX,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[y5,y2,y8,y3,h.q.ha,o7,o4,y0,g7,av,yn,hg,hk,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y5,y2,y8,h.bi,o7,o4,y0,g7,un,uv,yn,hg,hs,wax0,wax1,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[y5,y2,y8,y3,h.q.ha,o7,o4,y0,g7,av,yn,hg,hk,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y5,y2,y8,h.bi,o7,o4,y0,g7,un,uv,yn,hg,hs,wax0,wax1,wax2,wax3,q5]
   ·linarith only[y5,y8,h.bi,o7,o4,y0,g7,re,un,ur,yn,hs,rv,j0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[y2,y8,y3,h.q.ha,h.bi,o7,o4,y0,g7,av,yn,cm,hs,hL,hX,xmu,j0,y,q5]
   ·linarith only[y8,h.bi,o7,o4,y0,ut,av,ur,ue,yn,ay,cm,hs,rv,lmu,xmu,j0,y,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have g9:=h.pay.floor;have y0:=h.pay.pos;have y1:=h.q.he.1;have y2:=h.q.he.2;have y3:=h.q.hv.1;have y4:=h.q.hv.2;have y5:=h.q.hc;have y6:=h.q.hL;have y8:=h.q.hi;have o0:=h.q.ha;have o1:=h.q.hX;have o4:=h.cz;have o5:=h.bi;have o6:=h.b0;have o7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,j8⟩|⟨j0,j8⟩|⟨j0,j8⟩
  ·have extra:=mainY j0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y3,y4,o0,o6,o7,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y3,y4,o0,o6,o7,hg,hw,high.eq,wax0]
   ·linarith only[y5,o1,y3,o6,o7,o4,y0,g7,av,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q5|q5
    ·rcases step53 r (28) with q0|q0
     ·exfalso;linarith only[y3,y4,o0,o6,o7,hg,high.eq,wax0,q0]
     ·rcases h.uCases with q1|⟨q1,j4,j9,f3,f1⟩
      ·linarith only[y5,y6,o1,y8,o6,o4,y0,g7,yn,ya,hg,la,high.eq,wax0,wax1,q5,q0,q1]
      ·exfalso;linarith only[y2,y3,y4,o6,o7,hg,high.eq,wax0,q5,j9]
    ·linarith only[y5,y6,o1,y1,y8,o6,o7,o4,y0,ut,av,ay,ie,high.eq,j0,wax0,wax1,q5]
   ·rcases step53 r (25) with q5|q5
    ·linarith only[y5,y3,o6,o7,o4,y0,g7,un,av,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,q5]
    ·rcases h.vCases with q0|⟨q0,q8,j1,q6,f7,f4⟩
     ·rcases h.uCases with q1|⟨q1,j4,j9,f3,f1⟩
      ·rcases splitGap53 h.q.hp (by decide) (12) with q2|q2
       ·exfalso;linarith only[y2,q5,q2]
       ·rcases step53 a (0) with q7|q7
        ·linarith only[y5,y8,o5,o4,y0,g7,yn,high.eq,j0,wax0,wax1,wax2,wax3,q5,q0,q1,q2,q7]
        ·linarith only[y5,y8,y3,o6,o7,o4,y0,g7,yn,hg,high.eq,wax0,wax1,wax2,wax3,q1,q2,q7]
      ·linarith only[y5,y2,y8,y3,o6,o7,o4,y0,um,ay,hg,high.eq,wax0,wax1,wax2,wax3,j4,j9]
     ·linarith only[y5,y2,y8,o6,o7,o4,y0,g7,yn,hg,high.eq,wax0,wax1,wax2,wax3,q0,q8,f4]
   ·rcases step53 r (22) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exfalso;linarith only[y2,y3,y4,o0,o6,o7,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[y3,o0,o6,o7,hg,ie,high.eq,wax0,q5,q0]
    ·rcases h.vCases with q0|⟨q0,q8,j1,q6,f7,f4⟩
     ·rcases h.uCases with q1|⟨q1,j4,j9,f3,f1⟩
      ·linarith only[y5,y6,y2,y8,o6,o7,o4,y0,g7,yn,j0,wax0,wax1,wax2,q5,q0,q1]
      ·linarith only[y5,y6,y2,y8,y3,o6,o7,o4,y0,um,ay,hg,high.eq,wax0,wax1,wax2,j4,j9]
     ·linarith only[y5,y6,y2,y8,o6,o7,o4,y0,g7,yn,hg,high.eq,wax0,wax1,wax2,q0,q8,f4]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j5,j3⟩|⟨q5,j2,j5,j3⟩|⟨q5,j2,j5,j3,f5⟩|⟨q5,j2,j5,j3,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exfalso;linarith only[q5,q0]
      ·rcases h.vCases with q1|⟨q1,j4,j9,f3,f1,f8⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
        ·rcases splitGap53 h.modT (by decide) (30) with q7|q7
         ·linarith only[y5,y6,o1,y2,y3,o0,o5,o4,av,yn,hg,high.eq,high.w2,wax0,y7,q8,q2,q7]
         ·linarith only[y5,y6,o1,y2,y3,y4,o5,o4,g9,av,yn,high.eq,high.w2,j0,wax0,y7,q2,q7]
        ·rcases h.uCases with q7|⟨q7,f2,g4,g5,g6⟩
         ·rcases splitGap53 h.modT (by decide) (26) with q9|q9
          ·linarith only[y5,y6,o1,y1,y8,o5,o4,ay,lm,high.eq,j0,wax0,y7,q8,q1,q2,q7,q9]
          ·rcases step53 k (34) with j6|j6
           ·linarith only[y5,y6,o1,y3,o5,o4,g9,ay,ie,high.eq,high.w5,j0,wax0,y7,q8,q2,q7,j6]
           ·linarith only[y5,y6,o1,y1,y8,o5,o4,g9,yn,high.eq,j0,eq7,y7,q8,q1,q2,q7,j6]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q9|q9
          ·linarith only[y5,y6,o1,o5,o4,g9,um,ay,ie,lm,high.eq,j0,wax0,y7,q8,q1,g4,q9]
          ·linarith only[y5,y6,o1,y1,o5,o4,g9,um,ay,ie,high.eq,high.w5,j0,wax0,y7,q8,q1,q9]
       ·exfalso;linarith only[q5,f1]
     ·rcases step53 p (213) with q0|q0
      ·linarith only[y5,y6,o1,y2,y3,o5,o4,ut,yn,ie,high.eq,j0,wax0,y7,q5,j2,j3,q0]
      ·rcases h.vCases with q1|⟨q1,j4,j9,f3,f1,f8⟩
       ·rcases step53 e (0) with q2|q2
        ·linarith only[y5,y6,o1,y8,o0,o5,o4,ut,yn,high.eq,j0,wax0,y7,q5,j2,j3,q1,q2]
        ·rcases step53 k (34) with q7|q7
         ·linarith only[y5,y6,o1,y3,o5,o4,ut,yn,high.eq,high.w2,j0,wax0,y7,q5,j5,q0,q2,q7]
         ·linarith only[y5,y6,o1,o0,o5,o4,ut,yn,high.eq,j0,wax0,y7,q5,j5,j3,q1,q2,q7]
       ·linarith only[y5,y6,o1,y2,y8,o5,o4,g7,yn,high.eq,high.w2,j0,wax0,y7,j3,q1,j4,f8]
     ·rcases h.vCases with q0|⟨q0,q8,j1,q6,f7,f4⟩
      ·linarith only[y5,y6,o1,y2,o5,o4,ut,ay,lm,high.eq,high.w5,j0,wax0,y7,q5,j2,j3,q0]
      ·exfalso;linarith only[y2,y8,high.w2,j5,q0,q8]
     ·linarith only[y5,y6,o1,y1,y3,o5,o4,ut,ay,ie,lm,high.eq,j0,wax0,y7,q5,j2,j3]
     ·linarith only[y5,y6,o1,y1,y3,o5,o4,ut,ay,ie,lm,high.eq,j0,wax0,y7,q5,j2,j3]
    ·rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j5,j3⟩|⟨q5,j2,j5,j3⟩|⟨q5,j2,j5,j3,f5⟩|⟨q5,j2,j5,j3,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exfalso;linarith only[q5,q0]
      ·linarith only[y5,y6,o1,y8,o5,o4,g9,uv,av,ay,ie,lm,high.eq,high.w2,j0,wax1,ge8,q8]
     ·linarith only[y5,y6,o1,y3,o5,o4,ut,yn,lm,high.eq,high.w2,j0,wax1,ge8,q5,j2,j5,j3]
     ·linarith only[y5,y6,o1,y2,o5,o4,ut,uv,ay,ie,high.eq,high.w2,high.w5,j0,wax1,ge8,q5,j3]
     ·linarith only[y5,y6,o1,y1,y3,o5,o4,ut,ay,ie,lm,high.eq,j0,wax1,ge8,q5,j2,j3]
     ·linarith only[y5,y6,o1,y1,y3,o5,o4,ut,ay,ie,lm,high.eq,j0,wax1,ge8,q5,j2,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y6,o1,y8,y3,o5,o7,o4,y0,g7,av,yn,lm,la,high.eq,high.w2,j0,j8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 j0 with q5|⟨q5,j2,j5⟩|q5
   ·linarith only[y6,o1,y1,y8,y3,o6,o7,o4,y0,g7,av,yn,la,high.eq,j0,j8,y,q5]
   ·linarith only[y8,y3,o5,o7,o4,y0,g7,un,av,yn,lm,high.w2,j0,j8,y,q5,j2,j5]
   ·linarith only[y6,o1,y4,o5,o4,g9,ut,uv,av,ay,ie,lm,high.eq,high.w2,j0,j8,y,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y6,o1,y8,y3,o5,o7,o4,y0,g7,av,yn,cm,lm,la,high.eq,high.w2,j8,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
