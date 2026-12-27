import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.PointA3263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x288:Rules53 .a 32 ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q4,q9,f0⟩|⟨q2,q4,q9,f0,f7⟩|⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩
  ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,re,un,ue,yn,ezr,erz,q2,q4,q9,f0]
  ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.pole.1,h.oddLimit,re,un,ue,yn,ezr,erz,q2,q4,q9,f0,f7]
  ·rcases h.noGPay with q5|⟨q5,j0⟩|q5
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩
    ·rcases h.cash67 with q3|⟨q3,j2⟩
     ·linarith only[q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,av,ezr,erz,q2,q4,j2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.cz,h.limit,h.pay.pos,ut,ez,q2,q4,q5,q0,q6]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q4,j3,q7,q3]
     ·rcases step53 a (10) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,erz,q2,q4,q0,q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,j3,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ez,ezr,q2,q4,q7,j2,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ez,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,j3,q7]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q2,q4,q7,j2,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q2,q4,q7,j2,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q5,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,av,ezr,erz,q2,q4,q6]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩
    ·rcases h.cash67 with q3|⟨q3,j2⟩
     ·linarith only[q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,erz,az,q2,q4,q5,j2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q2,q4,q5,q0,q6]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q4,j3,q7,q3]
     ·rcases step53 a (10) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,erz,q2,q4,q0,q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,q2,q4,q0,q3,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,j3,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3]
    ·rcases h.neg hz with q3|⟨q3,j2⟩
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f9⟩|q8|q8|q8
       ·linarith only[q0,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q7,q1,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q2,q4,q0,q7,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,f9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f9⟩|q8|q8|q8
       ·linarith only[q0,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,q2,q4,q7,j1,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q7,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,f9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f9⟩|q8|q8|q8
       ·linarith only[q0,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ez,ezr,q2,q4,q7,q1,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q7,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,f9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·rcases h.zero67 with q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q4,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q4,q3,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q4,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q4,q3,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,j3,q7]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q2,q4,q7,j2,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q2,q4,q7,j2,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q3]
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
      ·linarith only[q0,q1]
      ·linarith only[q6,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q7,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q7,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,re,av,ezr,erz,q2,q4,q9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,rb,ez,ezr,erz,az,q2,q4]
  ·rcases h.vCases with q5|⟨q5,j0,j7,j5,f3,f6⟩
   ·rcases h.fix with q0|⟨q0,q6,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
     ·linarith only[h.q.hv.1,ez,kwz,q2,q3]
     ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j6,j8⟩|⟨q1,j1,j6,j8⟩|⟨q1,j1,j6,j8⟩|⟨q1,j1,j6,j8⟩|⟨q1,j1,j6,j8⟩
      ·linarith only[q0,q1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·rcases step53 r (8) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,q2,q4,q9,q5,q0,q3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,q2,q4,q9,q5,q0,j1,q8,j4]
       ·rcases step53 w (0) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,q2,q4,q9,q5,q0,q3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,q2,q4,q9,q0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,q2,q4,q9,q5,q0,j1,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,q2,q4,q9,q5,q0,j1,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,q2,q4,q9,q5,q0,j1,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,q2,q4,q9,q0,j1,j6,j8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,q2,q4,q9,q0,j1,j6,j8]
    ·rcases h.uCases with q3|⟨q3,j2,f1,f2,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
      ·linarith only[h.q.hv.1,ez,kwz,q2,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,q2,q4,q9,q5,q0,q3,q1]
     ·rcases h.cash67 with q1|⟨q1,j1⟩
      ·linarith only[q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,kwz,q2,q4,q9,q5,q3,f1,j1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q0|⟨q0,q6⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q5,j5,f6,ve,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q2,q4,q9,q5,f6,ve,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q4,q9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,uk,cm,hg,ie,q4,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q2,q4,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q2,q9,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q4,q9,q5]
  ·linarith only[h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,q2,q4,q9]
  ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g8:=h.q.he.1;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have o0:=h.cz;have o1:=h.bi;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y0,h.q.ha,o1,o3,o0,g7,g4,av,hg,ie,hs,hL,hX,wax0,wax1,q5]
    ·linarith only[y2,y1,o1,o3,o0,g7,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y0,h.q.ha,o1,o3,o0,g7,g4,av,hg,ie,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y1,o1,o3,o0,g7,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y0,h.q.ha,o1,o3,o0,g7,g4,av,hg,ie,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y1,o1,o3,o0,g7,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
   ·linarith only[y2,h.q.hi,o1,o3,o0,g7,g4,uk,ur,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[g8,y0,h.q.hr,h.q.ha,o1,o3,o0,g7,g4,av,cm,ie,hs,lmu,xmu,g0x0,y,q5]
   ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
    ·linarith only[g0x0,q0]
    ·linarith only[o1,o3,o0,g7,ut,uv,ur,ue,ie,hk,rv,lmu,xmu,g0x0,y,q5,q6]
    ·rcases nearDiv53 nuq with q3|⟨q3,j2⟩
     ·linarith only[y1,o1,o3,o0,g7,um,ut,uv,ie,hk,lmu,xmu,y,q5,q0,q6,q3]
     ·linarith only[h.q.hi,o1,o3,o0,g7,g4,uk,ur,ie,hk,rv,xmu,y,q0,q6,q3,j2]
    ·linarith only[o1,o3,o0,g7,ut,uv,ur,ue,cm,ie,hk,rv,lmu,xmu,y,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q5,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j3,q7,f5,f4⟩
     ·rcases h.uCases with q3|⟨q3,j2,f1,f2,f8⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q3,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,wax2,q0,j2,f1]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q6,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q0,q6,f4,q3]
   ·rcases h.mains60 high with ⟨q5,j0⟩|⟨q5,j0,j7,j5⟩|⟨q5,j0,j7,j5⟩|⟨q5,j0,j7,j5,f3⟩|⟨q5,j0,j7,j5,f3⟩
    ·rcases h.cash67 with q0|⟨q0,q6⟩
     ·linarith only[q5,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6]
    ·rcases step53 p (53) with q0|q0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j7,j5,q0]
     ·rcases step53 e (0) with q3|q3
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j5,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,q0,q3]
    ·rcases h.vCases with q0|⟨q0,q6,j3,q7,f5,f4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,j0,j5,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j7,q0,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x286:Rules53 .a 32 ⟨30000003000,30000003000,-23778125589,2321661048,14045419691,-16367064739,2321653048,0,7901869893,30000005000,1150220487,6337804554,-13134422033,3857243972,671747329,268109679,642873979⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q4,q9,f0⟩|⟨q2,q4,q9,f0,f7⟩|⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩
  ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,kz,kwz,q2,q4,q9,f0]
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,kz,kwz,q2,q4,q9,f0,f7]
  ·rcases h.noGPay with q5|⟨q5,j0⟩|q5
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,av,ezr,erz,q2,q4,q5,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pos,ut,ez,q2,q4,q5,q0,q6]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q4,q0,j3,q7,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with q1|q1
      ·rcases step53 r (4) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q4,q0,q3,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,ut,ay,erz,q2,q4,q0,q3,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pos,h.oddLimit,ut,erz,q2,q4,q5,q0,q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,ut,erz,az,q2,q4,q0,j3,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,q2,q4,q5,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ez,erz,az,q2,q4,q0,j3,q7]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ez,q2,q4,q5,q0,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q4,q0,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,q2,q4,q5,q0,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q4,q0,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.pos,h.pay.floor,ezr,erz,q2,q4,j0]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,um,ez,ezr,erz,az,q2,q4,q5,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,q2,q4,q5,q0,q6]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q4,q0,j3,q7,q3]
     ·rcases splitGap53 h.q.hp (by decide) (2) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q4,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pos,h.pay.floor,ut,ez,erz,q2,q4,q0,q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,ut,erz,az,q2,q4,q0,j3,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q4,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q4,q5,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ez,erz,az,q2,q4,q0,j3,q7]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q4,q5,q0,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q4,q0,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q0,q3]
     ·linarith only[q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,q2,q4,q5,q0,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q4,q0,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q4,q0,q3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,h.pay.floor,ezr,erz,q2,q4,q9]
  ·rcases h.noGPay with q5|⟨q5,j0⟩|q5
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,um,ut,ez,erz,az,q2,q4,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,ez,ezr,erz,q2,q4,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,ut,av,ez,erz,az,q2,q4,q5]
  ·rcases h.neg hz with q5|⟨q5,j0⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
    ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
    ·rcases h.vCases with q3|⟨q3,j2,f1,f2,f8,g0⟩
     ·rcases h.fix with q1|⟨q1,j1,j6⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pos,ut,q2,q4,q9,q5,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,av,uk,q2,q4,q9,q0,q3,q1,j6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q5,q3,f2,g0,ve]
   ·rcases h.fix with q0|⟨q0,q6,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
     ·linarith only[h.q.he.2,h.q.hv.1,q2,j0,q3]
     ·rcases h.vCases with q1|⟨q1,j1,j6,j8,g2,g1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,kwz,q2,q4,q9,q5,q0,q3,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
       rcases splitGap53 h.q.hp (by decide) (4) with q8|q8
       ·linarith only[q2,j0,q1,ve,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q5,q1,g1,q8]
    ·rcases h.cash67 with q3|⟨q3,j2⟩
     ·linarith only[q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,un,av,kwz,q2,q4,q9,q5,q6,j3,j2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.pos,ut,uv,ez,kz,kwz,q2,q4,q9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,uv,ez,kz,kwz,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,q4,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,q2,q4,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,q2,q9,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,q4,q9,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,q2,q4,q9,q5]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,ef,q2,q4,q9,q5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g8:=h.q.he.1;have y2:=h.q.hc;have y4:=h.q.hi;have o0:=h.cz;have o2:=h.b0;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,o2,o3,o0,g7,g4,un,av,hg,ie,hk,hL,hX,wax0,wax1,q5]
    ·linarith only[y2,y4,h.q.hv.2,o2,o3,o0,g7,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,o2,o3,o0,g7,g4,un,av,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y4,h.q.hv.2,o2,o3,o0,g7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,o2,o3,o0,g7,g4,un,av,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y4,h.q.hv.2,o2,o3,o0,g7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q5]
   ·linarith only[y2,y4,h.q.hr,h.q.hs,o0,g7,g4,ur,ue,ie,hk,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[g8,y4,h.q.ha,o2,o3,o0,g7,ut,av,ur,cm,ie,hs,lmu,xmu,g0x0,y,q5]
   ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
    ·linarith only[g0x0,q0]
    ·linarith only[g8,y4,o2,o3,o0,g7,ut,ur,ie,hk,rv,lmu,xmu,g0x0,y,q5,q6]
    ·rcases nearDiv53 nuq with q3|⟨q3,j2⟩
     ·linarith only[y4,o0,g7,g4,ut,uv,ie,hk,hs,lmu,xmu,y,q5,q0,q6,q3]
     ·linarith only[y4,h.q.hr,h.q.hs,o0,g7,g4,ur,ue,ie,hk,xmu,y,q0,q6,q3,j2]
    ·linarith only[g8,y4,o2,o3,o0,g7,ut,ur,cm,ie,hk,rv,lmu,xmu,y,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q5,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j3,q7,f5,f4⟩
     ·rcases h.uCases with q3|⟨q3,j2,f1,f2,f8⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q5,q0,q3,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q0,j2,f1]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q6,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q0,q6,f4,q3]
   ·rcases h.mains60 high with ⟨q5,j0⟩|⟨q5,j0,j7,j5⟩|⟨q5,j0,j7,j5⟩|⟨q5,j0,j7,j5,f3⟩|⟨q5,j0,j7,j5,f3⟩
    ·rcases h.cash67 with q0|⟨q0,q6⟩
     ·linarith only[q5,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,j0,q6]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·rcases step53 p (53) with q3|q3
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j0,j5,q0,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,hg,high.eq,high.w2,wax0,wax1,wax2,q5,j7,q0,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j7,j5,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j3,q7,f5,f4⟩
     ·rcases h.highCash64 high with ⟨q3,j2⟩|q3|⟨q3,j2,f1,f2⟩|⟨q3,j2,f1,f2⟩
      ·linarith only[q5,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5,q0,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j0,q0,j2,f1,f2]
      ·rcases step53 w (44) with q1|q1
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,q0,f2,q1]
       ·rcases step53 i (0) with q8|q8
        ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,j0,q0,f2,q1,q8]
        ·linarith only[h.q.he.2,j0,q0,q8]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j7,q0,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j0⟩|⟨q5,j0,j7,j5⟩|⟨q5,j0,j7,j5⟩|⟨q5,j0,j7,j5,f3⟩|⟨q5,j0,j7,j5,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,q5,j0,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,un,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,wax1,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q5,j0,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q5,j0,j5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,ie,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,ie,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x273:Rules53 .a 32 ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q4,q9,f0⟩|⟨q2,q4,q9,f0,f7⟩|⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,ue,yn,ezr,kwz,q4,f0]
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,un,ut,ue,yn,ezr,kwz,q4,f0,f7]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,yn,ezr,erz,q2,q4]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,yn,ezr,erz,q2,q4,q9]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,yn,ezr,erz,q2,q4]
  ·rcases h.vCases with q5|⟨q5,j0,j7,j5,f3,f6⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
    ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uk,yn,q2,q9,q5,q0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q0|⟨q0,q6⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,q2,q9,q5,j5,f6,ve,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,kz,q2,q9,q5,f6,ve,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,ut,av,uk,yn,ay,ez,kz,kwz,q2,q4,q9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,av,uk,yn,ay,ez,kz,kwz,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,uk,yn,cm,hg,q4,q5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,q2,q4,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,yn,cm,hg,q2,q9,q5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,q4,q9,q5]
  ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,q2,q4,q9]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,yn,cm,gr,her,hw,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.q.he.2;have y0:=h.q.hv.1;have y2:=h.q.hc;have y4:=h.q.hi;have o0:=h.cz;have o1:=h.bi;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[y2,g9,y4,y0,h.q.ha,h.b0,o3,o0,ut,av,yn,hg,hk,hL,wax0,wax1,q5]
    ·linarith only[y2,g9,y4,o1,o3,o0,un,ut,uv,yn,hg,hk,hL,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g9,y4,y0,h.q.ha,h.b0,o3,o0,ut,av,yn,hg,hk,wax0,wax1,wax3,q5]
    ·linarith only[y2,g9,y4,o1,o3,o0,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g9,y4,y0,h.q.ha,h.b0,o3,o0,ut,av,yn,hg,hk,wax0,wax1,wax3,q5]
    ·linarith only[y2,g9,y4,o1,o3,o0,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,q5]
   ·rcases h.vCases with q5|⟨q5,j0,j7,j5,f3,f6⟩
    ·linarith only[y2,y4,h.q.hr,h.q.hs,o1,o0,un,ut,ue,yn,hk,g0x0,wax0,wax2,q5]
    ·have vr:=hv q5
     linarith only[y2,g9,y4,o1,o3,o0,h.pay.pole.1,yn,hk,g0x0,wax0,wax2,q5,f6,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[g9,y4,y0,h.q.ha,h.b0,o3,o0,re,ut,av,yn,cm,hk,lmu,g0x0,y,q5]
   ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
    ·linarith only[g0x0,q0]
    ·linarith only[g9,y4,o1,o3,o0,ut,av,ue,yn,ay,hk,rv,lmu,g0x0,y,q5,q6]
    ·rcases nearDiv53 nuq with q3|⟨q3,j2⟩
     ·linarith only[g9,y4,h.q.hv.2,o1,o3,o0,ut,uv,yn,hk,lmu,y,q5,q0,q6,q3]
     ·rcases h.vCases with q1|⟨q1,j1,j6,j8,g2,g1⟩
      ·linarith only[y4,h.q.hr,h.q.hs,o1,o0,un,ut,ue,yn,hk,y,q0,q6,q3,j2,q1]
      ·have vr:=hv q1
       linarith only[g9,y4,o1,o3,o0,h.pay.pole.1,yn,hk,y,q0,q6,q3,j2,q1,g1,vr]
    ·linarith only[g9,y4,o1,o3,o0,ut,av,ue,yn,ay,cm,hk,rv,lmu,y,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,yn,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,ay,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,ay,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q5|⟨q5,j0,j7,j5,f3⟩
    ·rcases step53 r (22) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax2,q5,q0]
     ·rcases h.vCases with q3|⟨q3,j2,f1,f2,f8,g0⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,g0x0,wax0,wax2,q5,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,hg,high.eq,wax0,wax2,q5,q3,j2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,ay,hg,high.eq,wax0,wax2,j0,j7]
   ·rcases h.vCases with q5|⟨q5,j0,j7,j5,f3,f6⟩
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7,f5⟩|⟨q0,q6,j3,q7,f5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,ay,lm,high.w5,g0x0,wax0,wax1,wax2,q5,q0,q3]
      ·rcases h.cash67 with q1|⟨q1,j1⟩
       ·linarith only[q0,q1]
       ·rcases step53 r (21) with q8|q8
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,yn,hg,lm,high.w2,wax0,wax1,wax2,q3,q8]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,yn,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q3,q8]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,yn,hg,lm,high.eq,wax0,wax1,wax2,q5,q0,q3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,yn,ay,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q6,q3]
     ·rcases step53 r (21) with q3|q3
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,q5,q6,q3]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
       ·linarith only[h.q.he.2,q3,q1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ay,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q6,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q6]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q6]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,j0,f6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,ay,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,ay,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem payFreshA32x69:Rules53 .a 32 ⟨276799083,276799003,-260003646,100000200,114819191,-214818791,-23988850,0,43532536,253859042,3908257,22422912,-103884458,22615245,6462765,7165129,3769204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q4,q9,f0⟩|⟨q2,q4,q9,f0,f7⟩|⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,q2,q4,q9,f0]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,re,ezr,erz,q2,q4,q9,f0,f7]
  ·rcases h.noGPay with q5|⟨q5,j0⟩|q5
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,ezr,erz,q2,q4,q5,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.cz,h.limit,h.pay.pos,ut,ez,q2,q4,q5,q0,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q5,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q4,q5,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q4,q5,q0,j3,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q4,q5,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q4,q5,q7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.floor,yn,ya,ezr,erz,q2,q4,j0]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩|⟨q0,q6,j3,q7⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ez,ezr,erz,q2,q4,q5,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q4,q5,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q4,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,erz,q2,q4,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,erz,q2,q4,q0,j3,q7]
    ·rcases step53 p (62) with q3|q3
     ·rcases h.vCases with q1|⟨q1,j1,j6,j8,g2,g1⟩
      ·rcases step53 w (0) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,q2,q4,q5,q0,q7,q3,q1,q8]
       ·rcases step53 e (0) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,ut,q2,q4,q0,q7,q3,q1,q8,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ez,erz,q2,q4,q5,q0,q7,q3,j4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
       linarith only[h.q.he.1,h.q.hv.2,q2,q5,q7,q3,q1,j1,vr]
     ·rcases step53 a (2) with q1|q1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ay,ezr,erz,q2,q4,q7,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.oddLimit,un,ezr,erz,q2,q4,q7,q1,q8]
      ·rcases step53 e (0) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,erz,q2,q4,q5,q0,q7,q3,q1,q8]
       ·rcases step53 p (88) with j4|j4
        ·rcases step53 w (0) with j9|j9
         ·linarith only[h.q.hv.1,ez,q2,q5,q1,q8,j4,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ez,erz,q2,q4,q5,q0,q7,q8,j9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,re,ut,ez,erz,q2,q4,q0,q8,j4]
    ·rcases step53 k (8) with q3|q3
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,q2,q4,q0,q7,q3]
     ·rcases step53 p (87) with q1|q1
      ·rcases step53 a (2) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,q2,q4,q5,q7,q3,q1,q8]
       ·rcases step53 r (1) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q5,q3,q1,q8,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ez,erz,q2,q4,q5,q0,q7,q3,j4]
      ·rcases step53 a (2) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,q2,q4,q5,q7,q3,q8]
       ·rcases step53 p (88) with j4|j4
        ·rcases step53 r (1) with j9|j9
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q4,q5,q3,q8,j4,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ez,erz,q2,q4,q0,q3,q1,j9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,q4,q3,j4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,re,ezr,erz,q2,q4,q9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,rb,ez,ezr,erz,az,hz.hw,q2,q4]
  ·rcases splitGap53 h.q.hp (by decide) (3) with q5|q5
   ·linarith only[h.q.hv.1,ez,kwz,q2,q5]
   ·rcases h.vCases with q0|⟨q0,q6,j3,q7,f5,f4⟩
    ·rcases h.uCases with q3|⟨q3,j2,f1,f2,f8⟩
     ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,j6,j8⟩|⟨q1,j1,j6,j8⟩|⟨q1,j1,j6,j8⟩|⟨q1,j1,j6,j8⟩|⟨q1,j1,j6,j8⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
       ·linarith only[q3,q1,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,q2,q4,q9,q5,q0,q3,q8]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·rcases step53 r (8) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q5,q0,q3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,q2,q4,q9,q0,q3,j1,q8,j4]
       ·rcases step53 k (0) with j4|j4
        ·rcases step53 r (8) with j9|j9
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q5,q0,q3,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,q2,q4,q9,q3,j4,j9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q5,q0,q3,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q0,q3,j1,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q0,q3,j1,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q0,q3,j1,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q2,q4,q9,q0,q3,j1,j6,j8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q2,q4,q9,q0,q3,j1,j6,j8]
     ·rcases h.fix with q1|⟨q1,j1,j6⟩
      ·linarith only[j2,q1]
      ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,uk,ez,q2,q4,q9,q5,q0,q3,f1,j6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,q2,q4,q9,q5,q0,q3,q8]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q3|⟨q3,j2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q4,q9,q0,q7,f4,ve,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q2,q4,q9,q0,f4,ve,j2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,uk,ez,kz,kwz,q2,q4,q9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ez,kz,kwz,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q4⟩|⟨q2,q4,q9⟩|⟨q2,q4,q9⟩|⟨q2,q4⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,uk,cm,hg,ie,q4,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,q2,q4,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,q2,q9,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q4,q9,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,q2,q4,q9,q5]
   ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,ie,her,hw,q2,q4,q9,q5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g8:=h.q.he.1;have y0:=h.q.hv.1;have y2:=h.q.hc;have y4:=h.q.hi;have o0:=h.cz;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,y0,h.q.ha,o3,o0,g7,ut,av,hg,hk,hs,hL,hX,wax0,wax1,q5]
    ·linarith only[y2,y4,o3,o0,g7,g4,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,y0,h.q.ha,o3,o0,g7,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y4,o3,o0,g7,g4,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[y2,g8,y4,y0,h.q.ha,o3,o0,g7,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[y2,y4,o3,o0,g7,g4,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q5]
   ·linarith only[y2,g8,y4,h.q.hs,o3,o0,g7,ut,ur,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[g8,y4,y0,h.q.ha,o3,o0,g7,g4,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,q5]
   ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
    ·linarith only[g0x0,q0]
    ·linarith only[g8,y4,o3,o0,g7,ut,uk,ie,hk,hs,rv,lmu,xmu,g0x0,y,q5,q6]
    ·rcases nearDiv53 nuq with q3|⟨q3,j2⟩
     ·linarith only[y4,o3,o0,g7,g4,ut,uv,ie,hk,hs,lmu,xmu,y,q5,q0,q6,q3]
     ·linarith only[g8,y4,h.q.hs,o3,o0,g7,ut,ur,hk,hs,rv,xmu,y,q0,q6,q3,j2]
    ·linarith only[g8,y4,o3,o0,g7,ut,uk,cm,ie,hk,hs,rv,lmu,xmu,y,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q5,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j3,q7,f5,f4⟩
     ·rcases h.uCases with q3|⟨q3,j2,f1,f2,f8⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q5,q0,q3,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,j2,f1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,q0,q6,f4]
   ·rcases h.mains60 high with ⟨q5,j0⟩|⟨q5,j0,j7,j5⟩|⟨q5,j0,j7,j5⟩|⟨q5,j0,j7,j5,f3⟩|⟨q5,j0,j7,j5,f3⟩
    ·rcases h.vCases with q0|⟨q0,q6,j3,q7,f5,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,un,av,hg,high.eq,high.w2,wax0,wax1,wax2,j0,q3]
      ·rcases h.uCases with q1|⟨q1,j1,j6,j8,g2⟩
       ·rcases step53 k (26) with q8|q8
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j0,q3,q1,q8]
        ·rcases step53 T (11) with j4|j4
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,j0,q0,q3,q1,q8,j4]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q0,q3,q1,q8,j4]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
        ·rcases step53 T (10) with j4|j4
         ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j0,q0,j6,q8,j4]
         ·rcases step53 b (0) with j9|j9
          ·rcases step53 i (0) with g3|g3
           ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,um,lm,high.w5,g0x0,wax0,wax1,wax2,j0,q0,j6,q8,j9,g3]
           ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.pos,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q3,j4,j9,g3]
          ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pos,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q3,j4,j9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j0,q0,q8]
     ·linarith only[q5,f5]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·rcases step53 p (53) with q3|q3
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j0,j5,q0,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hg,high.eq,high.w2,wax0,wax1,wax2,q5,j7,q0,q3]
     ·rcases h.vCases with q3|⟨q3,j2,f1,f2,f8,g0⟩
      ·rcases step53 p (79) with q1|q1
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5,q0,q3,q1]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j0,q0,q3,q1]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j5,q0,q3,j2,g0]
    ·rcases h.vCases with q0|⟨q0,q6,j3,q7,f5,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,j0,q0,q3]
      ·rcases step53 a (2) with q1|q1
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5,q0,q3,q1]
       ·rcases step53 p (53) with q8|q8
        ·rcases step53 e (0) with j4|j4
         ·linarith only[h.q.hi,j0,q0,j4]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,q5,j5,q0,q3,j4]
        ·rcases step53 e (0) with j4|j4
         ·linarith only[h.q.hi,j0,q0,j4]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,q5,q0,q3,q8,j4]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j7,q0,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have add69:=prices ⟨276799083,276799003,-260003646,100000200,114819191,-214818791,-23988850,0,43532536,253859042,3908257,22422912,-103884458,22615245,6462765,7165129,3769204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payFreshA32x69⟩
  norm_num[Line53.total,Line53.offset] at add69
  have p2:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1991208300,1352062800,-1824021700,587310200,919761900,-1106455900,-51866600,0,517420400,2613526000,29600000,157659500,-878363050,248362800,64365900,0,41393300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y61⟩
  norm_num[Line53.total,Line53.offset] at p3
  have new0:=prices ⟨18063129,17676744,-16603074,5470941,8247645,-13717986,-417908,0,5252646,16248754,249583,2733663,-7827037,2521266,380993,0,420208⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA32_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA32_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·have rpay71PriceProofA3263x273:=prices ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x273⟩
   norm_num[Line53.total,Line53.offset] at rpay71PriceProofA3263x273
   linarith only[b.tn,gate.crossFour68,fit65.volume,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,band.cap,band.cc,fee,mn,p2,rpay71PriceProofA3263x273]
  ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.volume,mn,band.cc,p2,fee]
  ·intro db0 dt0 du0 ix0; left
   rcases band.layer32 rfl with layer|layer|layer
   ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.den,mn,band.cap,band.cc,p2,p3,fee,layer]
   ·linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,mn,band.cap,band.cc,band.xx,p2,new1,fee,layer]
   ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,mn,band.cc,band.xx,p2,p3,new0,new1,fee,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases band.layer32 rfl with layer|layer|layer
   ·have extra72a286x0:=prices ⟨30000003000,30000003000,-23778125589,2321661048,14045419691,-16367064739,2321653048,0,7901869893,30000005000,1150220487,6337804554,-13134422033,3857243972,671747329,268109679,642873979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x286⟩
    norm_num[Line53.total,Line53.offset] at extra72a286x0
    have extra72a286x1:=prices ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x1x60⟩
    norm_num[Line53.total,Line53.offset] at extra72a286x1
    right;right;right
    linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,band.xx,fee,p2,p3,jn,lm,gm,failure,layer,band.mn,extra72a286x0,extra72a286x1]
   ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.sn,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p2,new1,jn,lm,gn,gm,failure,fee,layer]
   ·rcases band.earlyLine32 rfl with mass70|mass70|mass70
    ·right;right;right
     have rpay71PriceProofA3263x286:=prices ⟨30000003000,30000003000,-23778125589,2321661048,14045419691,-16367064739,2321653048,0,7901869893,30000005000,1150220487,6337804554,-13134422033,3857243972,671747329,268109679,642873979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x286⟩
     norm_num[Line53.total,Line53.offset] at rpay71PriceProofA3263x286
     linarith only[u0,b.n3,b.p9,b.p15,b.p16,b.dn,b.tn,b.sn,b.hm,b.ixn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,p3,new0,jn,lm,gm,failure,layer,mass70,band.mn,rpay71PriceProofA3263x286]
    ·right;right;left;linarith only[b.n1,b.n3,b.p9,b.p10,b.p15,b.p17,b.tn,b.sn,b.ha,b.r4,band.cc,band.xx,u0,fee,mn,new1,jn,lm,gn,gm,failure,layer,gate.short41b,mass70,b.n0,b.p8,b.p11,b.p16,b.r0,b.r6,jo,ln,jt]
    ·right;right;right
     have rpay71PriceProofA3263x286:=prices ⟨30000003000,30000003000,-23778125589,2321661048,14045419691,-16367064739,2321653048,0,7901869893,30000005000,1150220487,6337804554,-13134422033,3857243972,671747329,268109679,642873979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x286⟩
     norm_num[Line53.total,Line53.offset] at rpay71PriceProofA3263x286
     have rpay71PriceProofA3263x288:=prices ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x288⟩
     norm_num[Line53.total,Line53.offset] at rpay71PriceProofA3263x288
     linarith only[b.tn,gate.crossFour68,u0,b.n0,b.p9,b.p15,b.p16,b.dn,b.sn,b.hm,b.ixn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,add69,p2,new1,jn,lm,gm,failure,mass70,band.mn,rpay71PriceProofA3263x286,rpay71PriceProofA3263x288]
  ·linarith only[b.n3,b.p9,b.p15,b.p16,b.op1,b.bn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,u0,fit65.range,mn,band.cap,band.cc,band.xx,p2,new1,jt,ln,lm,gn,failure,fee]
