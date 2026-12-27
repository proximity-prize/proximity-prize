import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalwideB128e
import ProximityPrize.SubmissionBinaryLower.LocalwideB128d
import ProximityPrize.SubmissionBinaryLower.LocalwideB128z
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
theorem unitG128x132p2:MixRules62 .psi 128 ⟨9789476684,9789476684,-9507014544,2167802950,5551495696,-7719298246,-1479741330,0,134337364,120,140350882,50000000200,-3033658513,10,299044001,0,42458810⟩ 242558904:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j7,f5,g1⟩|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
  ·rcases mix with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,q2,j7,g1,j6]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,ezr,erz,q2,j7,g1,j6,f2]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
  ·rcases mix with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,re,av,ezr,erz,hz.hw,q2,j7,q8,q0,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q2,j7,q8,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,j5]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j0⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q2,j7,q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q2,j7,q8,j5,q1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q6]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j0⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q2,j7,q8,q1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q2,j7,q8,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q2,j7,q8,j5,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q2,j7,q8,q1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q2,j7,q8,q1,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,re,ut,erz,q2,j7,q8,q7,j5]
    ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q1]
     ·linarith only[q0,q1]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j0⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q2,j7,q8,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q2,j7,q8,j5,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q2,j7,q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q6]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q5⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q2,j7,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q2,j7,q8,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q2,j7,q8,j5,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q2,j7,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.pay.pole.1,ut,rb,ez,ezr,erz,hz.hw,q2,j7,q8,j3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
  ·rcases h.zeros60 with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,re,ezr,erz,az,hz.hw,q2,j7,q3,q8,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,q2,j7,q8,q0,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,rb,q2,j7,q8,q0,q4,f3,ve,vr,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,re,ut,erz,q2,j7,j3,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
  ·rcases h.zeros60 with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,re,ezr,erz,az,hz.hw,q2,j7,q3,q8,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,q2,j7,q8,q0,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,rb,q2,j7,q8,q0,q4,f3,ve,vr,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,erz,q2,j7,j3,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
  ·rcases mix with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q2,j7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q2,j7,q8,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,j7,q3,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7,f5⟩|⟨q2,j7,f5⟩|⟨q2,j7⟩
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,j7,q3,q4,q2,q0,re,un,um,ur,ue,yn,ya,ay,rb,ef,gr,her,lf,h.q.he.1,ie,hw]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,j7,q3,q0,q7]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,j7,q3,q4]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,j7,q3,q7]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
  ·rcases hf with q3|q3
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,q2,j7,q3,q9]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,q2,j7,q3,q0,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,q2,j7,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,q2,j7,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,j7,q3,q9]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q2,j7,q3,q0,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q2,j7,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q2,j7,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
  ·rcases id hp with q3|⟨q3,q8⟩|q3
   ·linarith only[q2,q3]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q4]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,q2,f5,q8,q7]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q4]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,f5,q3,q4]
  ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q8]
   ·linarith only[q2,q3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,gr,her,hw,q2,f5,q8]
  ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q8]
   ·linarith only[q2,q3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q2,j7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.pole.1;have y4:=h.pay.pos;have y6:=h.q.he.2;have y9:=h.q.hv.2;have o0:=h.q.hc;have o2:=h.q.hi;have o4:=h.q.ha;have o7:=h.cz;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,hL,wax1,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q0,q5,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q0,q5,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q0,q1,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,hL,wax0,wax1,q0,q5]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q0,q5,j1]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q0,q5,j1]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax1,q0,q1,q9]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,hL,wax1,q3,q6,j0]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q1,j0,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q1,j0,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q1,q6,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,hL,wax1,q3,q6,j0]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax1,q1,j0,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax1,q1,j0,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax1,q1,q6,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q0,q1,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax1,q0,q1,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,wax3,q0,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q0,q1,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,q5]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,wax3,q0,j1]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,wax3,q0,j1]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax3,q0,q1,q9]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,wax3,q1,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q1,q6,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax1,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax1,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax1,wax3,q1,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax3,q1,q6,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q0,q1,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax3,q0,q1,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q0,q1,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q3,q1,j1]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax3,q0,q1,q9]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,wax3,q1,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q1,q6,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax1,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax1,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hs,g0x0,wax1,wax3,q3,q0,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hs,g0x0,wax3,q3,q0,q6,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q0,q1,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax3,q0,q1,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,re,ut,av,hs,rv,lmu2,g0x0,wax2,q3,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,re,ut,av,hs,rv,lmu2,g0x0,wax2,q3,q9]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax2,q3,q1,q5]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,re,ut,av,hs,rv,lmu,g0x0,wax2,q0,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax2,q3,q1,q5]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hs,wax0,wax2,q3,q1,j1]
      ·rcases h.vCases with q6|⟨q6,j0,j2,j8,g0,f6⟩
       ·rcases step53 w (0) with j9|j9
        ·linarith only[o0,o2,o7,y4,y0,re,ut,uk,hk,g0x0,wax0,wax2,q9,q6,j9]
        ·rcases step53 i (0) with j4|j4
         ·linarith only[o0,y6,h.q.hv.1,o9,t0,o7,y4,y0,ut,hk,g0x0,wax0,wax2,q9,j9,j4]
         ·linarith only[o0,y6,o9,t0,o7,y4,y0,re,ut,hk,g0x0,wax0,wax2,q9,q6,j4]
       ·have vr:=hv q6
        rcases nearDiv53 nuq2 with j9|⟨j9,f7⟩
        ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,hs,g0x0,wax0,wax2,q3,q9,q6,f6,j9]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j4|j4
         ·linarith only[y6,vr,j4]
         ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,hs,g0x0,wax0,wax2,q9,q6,f6,j4]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q0|q0
    ·linarith only[y6,o2,o4,o9,t0,o7,y4,y0,ut,av,cm,hs,hL,lmu2,g0x0,y2,y,q3,q0]
    ·linarith only[y6,o2,o4,o9,t0,o7,y4,y0,ut,av,cm,hs,lmu2,lmu,g0x0,y2,y,q3,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
    ·rcases nu with q1|q1
     ·linarith only[y6,o2,y9,o9,t0,o7,y4,y0,un,av,cm,hs,lmu,g0x0,y2,y,q3,q0,q1]
     ·linarith only[y6,o2,y9,o9,t0,o7,y4,y0,ut,cm,hs,lmu2,g0x0,y2,y,q3,q0,q1]
    ·rcases nu with q1|q1
     ·linarith only[y6,o2,o9,t0,o7,y4,y0,re,un,av,cm,hs,rv,lmu,g0x0,y2,y,q4,q1]
     ·linarith only[y6,o2,o9,t0,o7,y4,y0,re,ut,cm,hs,rv,g0x0,y2,y,q0,q4,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases step53 r (115) with q0|q0
     ·rcases step53 i (0) with q1|q1
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0,q1]
      ·rcases step53 r (114) with q6|q6
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q6]
       ·rcases step53 a (0) with j9|j9
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax1,q3,q8,q1,q6,j9]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q0,j9]
     ·rcases h.vCases with q1|⟨q1,q5,q9,j1,f1,f8⟩
      ·rcases h.highCash64 high with ⟨q6,j0⟩|q6|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,high.eq,g0x0,wax0,wax1,q8,q0,q1,q6]
       ·rcases splitGap53 h.q.hp (by decide) (57) with j9|j9
        ·linarith only[h.q.he.2,q0,j9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,q8,q0,q1,q6,j9]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j9|j9
        ·linarith only[ay,j0,j9]
        ·rcases step53 r (116) with j4|j4
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,q8,j9,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,q8,q1,j4]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j2]
      ·rcases step53 r (116) with q6|q6
       ·linarith only[hg,high.eq,wax0,q5,j1,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,q8,q1,q5,f8,q6]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3,j6]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax2,j3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax2,j3,q0]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,q8,q7]
     ·linarith only[wax0,q0]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·rcases step53 p (373) with q1|q1
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,j3,j6,q7,q1]
      ·rcases h.vCases with q6|⟨q6,j0,j2,j8,g0,f6⟩
       ·rcases step53 i (0) with j9|j9
        ·linarith only[h.q.hc,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j3,j6,q7,q6,j9]
        ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q8,q7,q1,q6,j9]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j6,q7,q6,j0,f6]
     ·linarith only[wax0,q0]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
     ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·rcases step53 r (85) with q6|q6
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,q8,q0,q6]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j6,q0,q9,q6]
      ·linarith only[wax0,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j6,q7]
     ·linarith only[wax0,q0]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j6,q7]
     ·linarith only[wax0,q0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q3,q8,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,j3,j6,q4]
     ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
      ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,y7,j6,q0,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j6,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j6,q4]
    ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q3,q8,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,un,av,ie,high.eq,g0x0,wax1,ge8,j3,j6,q4]
     ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
      ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax1,ge8,j6,q0,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q8,j6,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q8,j6,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q3|⟨q3,q8⟩|q3
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q3]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q3,q8]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4,q7,j5,f0⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.cz,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q3,q0,q4]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q1]
     ·rcases h.vCases with q6|⟨q6,j0,j2,j8,g0,f6⟩
      ·rcases step53 k (181) with j9|j9
       ·rcases step53 i (0) with j4|j4
        ·linarith only[h.q.ha,lm,high.eq,g0x0,q3,q4,j9,j4]
        ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,y2,q3,q4,j5,q1,q6,j4]
       ·rcases step53 p (194) with j4|j4
        ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,y2,q3,q7,j5,q6,j9,j4]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,y2,q7,q6,j9,j4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,q3,j5,q6,j0,f6]
    ·rcases h.vCases with q1|⟨q1,q5,q9,j1,f1,f8⟩
     ·rcases step53 k (181) with q6|q6
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,q3,q4,q1,q6]
      ·rcases step53 p (192) with j9|j9
       ·rcases step53 w (341) with j4|j4
        ·linarith only[h.q.he.2,high.eq,g0x0,q3,q7,j5,q1,q6,j9,j4]
        ·rcases h.highCash64 high with ⟨f9,g2⟩|f9|⟨f9,g2,g5,g3⟩|⟨f9,g2,g5,g3⟩
         ·linarith only[q0,f9]
         ·linarith only[h.q.he.2,lm,high.eq,g0x0,q4,q1,j4,f9]
         ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,y2,q3,q1,q6,g2,g5,g3]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,y2,q1,q6,g2,g3]
       ·rcases step53 r (170) with j4|j4
        ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,q4,j4]
        ·rcases step53 w (341) with f9|f9
         ·rcases step53 p (194) with g4|g4
          ·linarith only[h.q.he.2,high.eq,g0x0,q3,q7,j5,q1,q6,f9,g4]
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,g0x0,g0x1,y,y2,q1,q6,j4,f9,g4]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,y2,q1,q6,j9,f9]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q7,q1,q5]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q3,q4,j5]
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q3,q4,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q3|⟨q3,q8,j3⟩|q3
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q3]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q3,q8]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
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
theorem pay71PriceProofG12863x116:MixRules62 .aux 128 ⟨1000003000,979067899,-939808584,313045910,454590467,-304331913,-48861516,0,118939880,5000,13957234,970486852,-405206034,69107540,29721463,25637148,4071793⟩ 11517907:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j7,f5,g1⟩|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
  ·rcases mix with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,kz,kwz,j7,f5,g1,j6]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,kz,kwz,j7,f5,g1,j6,f2]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
  ·rcases mix with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,hz.hw,q2,j7,q8,q0,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,ez,ezr,q2,j7,q8,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q2,j7,q8,j5]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q5⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q2,j7,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q2,j7,q8,j5,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q2,j7,q8,q7,j5]
    ·rcases h.vCases with q1|⟨q1,q5,q9,j1,f1,f8⟩
     ·rcases h.noGPay with q6|⟨q6,j0⟩|q6
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q6]
      ·linarith only[q0,q6]
      ·rcases h.zero67 with j9|j9|j9|⟨j9,f7⟩|j9|j9|j9
       ·linarith only[q0,j9]
       ·linarith only[q4,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,f7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q2,j7,q8,j5,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,j9]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q2,j7,q8,j5,q1,q5,f8,ve,vr]
    ·rcases h.vCases with q1|⟨q1,q5,q9,j1,f1,f8⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j0⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q2,j7,q8,j5,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,j7,q8,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,j7,q8,j5,q1,q5,f8,ve,vr,vw]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,rb,ez,ezr,erz,hz.hw,q2,j7,q8,j3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
  ·rcases h.zeros60 with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,hz.hw,q2,j7,q3,q8,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,q2,j7,q8,q0,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q2,j7,q8,q0,q4,f3,ve,vr,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q2,j7,j3,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,rb,q2,j7,j6,q0,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q2,j7,j6,q0,q4,f3,ve,vr,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q2,j7,j6,q0,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,j7,j6,q0,q4,f3,ve,vr,vw,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
  ·rcases h.zeros60 with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,hz.hw,q2,j7,q3,q8,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,q2,j7,q8,q0,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q2,j7,q8,q0,q4,f3,ve,vr,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,j7,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q2,j7,j3,j6,q4]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,rb,q2,j7,j6,q0,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q2,j7,j6,q0,q4,f3,ve,vr,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q2,j7,j6,q0,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,j7,j6,q0,q4,f3,ve,vr,vw,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
  ·rcases mix with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
    ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
    ·rcases h.neg hz with q1|⟨q1,q5⟩
     ·rcases h.vCases with q6|⟨q6,j0,j2,j8,g0,f6⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,j7,q8,j3,q0,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,j7,q8,j3,q1,q6,j8,f6,ve]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,q2,j7,q8,j3,q0,q1,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q2,j7,q8,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,j7,q3,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7,f5⟩|⟨q2,j7,f5⟩|⟨q2,j7⟩
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,j7,q3,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,j7,q3,q0,q7]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,j7,q3,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,j7,q3,q7]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
  ·rcases hf with q3|q3
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,q2,j7,q3,q0,q9]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,q2,j7,q3,q0,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,q2,j7,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,q2,j7,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,j7,q3,q0,q9]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q2,j7,q3,q0,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q2,j7,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q2,j7,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
  ·rcases id hp with q3|⟨q3,q8⟩|q3
   ·linarith only[q2,q3]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q4]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,q2,f5,q8,q7,q1]
     ·rcases h.vCases with q6|⟨q6,j0,j2,j8,g0,f6⟩
      ·linarith only[h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ef,gr,her,q2,f5,q8,q7,q1,q6]
      ·rcases step53 r (129) with j9|j9
       ·linarith only[hg,q3,q1,j0,j8,j9]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,q2,f5,q8,q7,q1,q6,j0,f6,j9]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q4]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,f5,q3,q4]
  ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q8]
   ·linarith only[q2,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q2,f5,q8]
  ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q8]
   ·linarith only[q2,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q2,j7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.pole.1;have y4:=h.pay.pos;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o2:=h.q.hi;have o4:=h.q.ha;have o7:=h.cz;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,hL,hX,wax1,q3,q1,q5]
      ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax0,wax1,q0,q5,q9,j1]
      ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax0,wax1,q0,q5,q9,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,q0,q1,q5,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,hL,hX,wax0,wax1,q0,q5]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,q0,q5,q9,j1]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,q0,q5,q9,j1]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hk,wax0,wax1,q0,q1,q5,q9]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,hL,hX,wax1,q3,q6,j0]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,q1,j0,j2,j8]
       ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax0,wax1,q1,j0,j2,j8]
       ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax0,wax1,q1,q6,j0,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,hL,hX,wax1,q3,q6,j0]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,q1,j0,j2,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,q1,j0,j2,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,q1,q6,j0,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax0,wax1,q0,q1,j0,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,q0,q1,j0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax1,wax2,wax3,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax1,wax2,wax3,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,wax3,q0,q9,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax3,q0,q1,q5,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax1,wax2,wax3,q3,q1,q5]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,wax2,wax3,q0,j1]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,wax3,q0,q9,j1]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hk,wax0,wax3,q0,q1,q5,q9]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax1,wax2,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax1,wax2,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,wax3,q1,j2,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax3,q1,q6,j0,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax1,wax2,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax1,wax2,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,wax3,q1,j2,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax3,q1,q6,j0,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax3,q0,q1,j0,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax3,q0,q1,j0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax1,wax2,wax3,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax1,wax2,wax3,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax1,wax2,wax3,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax3,q0,q1,q5,q9]
     ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax1,wax2,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax1,wax2,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hk,g0x0,wax1,wax2,wax3,q3,q1,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hk,g0x0,wax3,q3,q1,q6,j0,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q5,q6]
       ·linarith only[hg,q5,q6]
       ·linarith only[hg,q5,q6]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax3,q0,q1,j0,j2]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax1,wax2,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax1,wax2,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,wax2,wax3,q1,j8]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax3,q1,q6,j0,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax1,wax2,wax3,q3,q6,j0]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax1,wax2,wax3,q3,q6,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hk,g0x0,wax1,wax2,wax3,q3,q0,j8]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hk,g0x0,wax3,q3,q0,q6,j0,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax3,q0,q1,j0,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax3,q0,q1,j0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,wax2,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,y8,o9,t0,o7,y4,y0,re,un,av,hg,hk,lmu2,xmu2,wax2,q3,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hk,wax0,wax1,wax2,q3,q1,q5]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hk,wax0,wax1,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,y8,o9,t0,o7,y4,y0,re,un,av,hg,hk,lmu2,xmu2,wax2,q3,q9]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hk,wax0,wax1,wax2,q3,q1,q5]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hk,wax0,wax1,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hk,wax0,wax1,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,y8,o9,t0,o7,y4,y0,re,un,av,hg,hk,lmu,xmu,wax2,q0,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,wax2,q3,q1,q5]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,wax2,q3,q1,j1]
      ·linarith only[o0,y6,o2,y9,o9,t0,o7,y4,y0,ut,hg,hk,wax0,wax1,wax2,q3,q1,j1]
      ·rcases h.vCases with q6|⟨q6,j0,j2,j8,g0,f6⟩
       ·linarith only[o0,o2,h.q.hr,h.q.hs,h.bi,o7,y4,y0,re,ut,hk,g0x0,wax0,wax1,wax2,q9,q6]
       ·have vr:=hv q6
        linarith only[o0,y6,o2,o9,t0,o7,y4,y0,hk,g0x0,wax0,wax1,wax2,q9,q6,f6,vr]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q0|q0
    ·linarith only[y6,o2,y8,o4,o9,t0,o7,y4,y0,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,q3,q0]
    ·linarith only[y6,o2,o4,o9,t0,o7,y4,y0,ut,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,q3,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
    ·rcases nu with q1|q1
     ·linarith only[y6,o2,y8,o4,o9,t0,o7,y4,y0,av,cm,hk,lmu,xmu,g0x0,y2,y,q3,q0,q1]
     ·linarith only[y6,o2,y9,o9,t0,o7,y4,y0,ut,cm,hk,lmu2,xmu2,g0x0,y2,y,q3,q0,q1]
    ·rcases nu with q1|q1
     ·linarith only[y6,o2,o4,o9,t0,o7,y4,y0,re,ut,av,cm,hk,lmu,xmu,g0x0,y2,y,q4,q1]
     ·rcases h.bucket hg with q6|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩
      ·linarith only[g0x0,q6]
      ·linarith only[y6,o2,o9,t0,o7,y4,y0,re,ut,hk,rv,xmu2,g0x0,y2,y,q0,q4,q1,j0]
      ·rcases h.vCases with j9|⟨j9,f7,g7,g8,g9,g6⟩
       ·linarith only[o2,h.q.hr,h.q.hs,h.bi,o7,y4,y0,re,ut,hk,xmu2,y2,y,q0,q4,q1,q6,j0,j9]
       ·have vr:=hv j9
        linarith only[y6,o2,o9,t0,o7,y4,y0,hk,xmu2,y2,y,q0,q4,q1,q6,j0,j9,g6,vr]
      ·linarith only[y6,o2,o9,t0,o7,y4,y0,re,ut,cm,hk,rv,xmu2,y2,y,q0,q4,q1,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,q8]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j6]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,wax2,j3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,wax0,wax1,wax2,j3,q0]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,q8,q7]
     ·linarith only[wax0,q0]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·rcases h.vCases with q1|⟨q1,q5,q9,j1,f1,f8⟩
      ·rcases step53 p (373) with q6|q6
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q8,j3,j6,q7,q6]
       ·rcases step53 b (0) with j9|j9
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j3,j6,q7,q1,q6,j9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q7,q6,j9]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j6,q7,q1,q5,f8]
     ·linarith only[wax0,q0]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
     ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·rcases step53 r (85) with q6|q6
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,q8,q0,q6]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j6,q0,q9,q6]
      ·linarith only[wax0,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j6,q7]
     ·linarith only[wax0,q0]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j6,q7]
     ·linarith only[wax0,q0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q3,q8,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,j3,j6,q4]
     ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
      ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,y7,j6,q0,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j6,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j6,q4]
    ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q3,q8,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,j3,j6,q4]
     ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
      ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax1,ge8,j6,q0,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q8,j6,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q8,j6,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

theorem affineBands128 {z y j c x : ℚ} (band : Band53 128 z y j c x) (young : y < 2304) :
    y ≤ 2048 ∧ z+10*j+256 ≤ 3*y ∧ 44*z+100*j+c+7080 ≤ 39*y := by
 rcases band.strong128 rfl with small|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,_,_⟩|a
 ·rcases band.p128 rfl with ⟨a,b,d,e,_⟩|⟨a,_,d,e⟩|⟨a,_⟩|⟨a,_,_⟩|⟨a,_,_,_⟩|a
  ·refine ⟨?_,?_,?_⟩ <;> linarith only[a,b,d,e]
  ·have b:=(band.envelope128 rfl).1 a
   refine ⟨?_,?_,?_⟩ <;> linarith only[a,b,d,e]
  all_goals linarith only[a,small]
 all_goals first | linarith only[young,a] | (refine ⟨?_,?_,?_⟩ <;> linarith only[a,b,d,band.cc])

theorem wideH74G128 {x:ℕ→ℚ} {z ee db dt du ix sl back joint cr xr sr w2 j l g boost:ℚ}
 (b:Base53 x z ee db dt du ix sl back)
 (band:Band53 128 ((x 18 - x 19) / 2) (x 15 - 2 * x 19) joint cr xr)
 (u0:du ≤ db)
 (fee:4 * sr ≤ 21 * (8 * ((x 18 - x 19) / 2) + (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2))) + 12 * (8 * ((x 18 - x 19) / 2) + 2 * x 10 - 4 * (x 17 + x 15 - x 19) - 4 * x 14))
 (mfee:2 * w2 ≤ 28 * ((x 18 - x 19) / 2) + 5 * (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2)) + 2 * (8 * ((x 18 - x 19) / 2) + 2 * x 10 - 4 * (x 17 + x 15 - x 19) - 4 * x 14))
 (jn:0 ≤ j)
 (lm:l ≤ x 4)
 (gn:0 ≤ g)
 (failureB:-340868128000+1100000*(x 1)+20000*(back+boost)+3863250*(x 4)+1413000*(x 5)-1336750*(x 6)-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0)
 (young:x 15-2*x 19<2304)
 (jB72:JWitnessB72 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr w2) :
  1127994428699520-3561182000*(x 1)-98640400*(back+boost)-1813420525*(x 4)-3047282880*(x 5)+4434357795*(x 6)-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∨
  1147893392809984-3629052800*(x 1)-97132160*(back+boost)+1369518808*(x 4)-3259896440*(x 5)+4505231208*(x 6)-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0:=by
 obtain ⟨yu,bounde,boundd⟩:=affineBands128 band young
 obtain ⟨modeJ,JJ,capJ,payJ⟩:=jB72
 cases modeJ <;> simp only[JFee72] at capJ
 ·have sumJ:=payJ ⟨5372299155456,4963350865920,-5787031967744,1160343557440,3541648992960,-4701992550400,-848047723200,0,201988140055,9403985100800,109413498880,-1122023879680,-1965983154130,0,185902362590,0,37342935070⟩ 99983125590 71597133650 ⟨by decide,by decide,by decide,wideB128e⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  right
  linarith only[u0,b.p9,b.p14,b.p15,b.sn,b.ha,b.hb,b.r4,band.cc,fee,jn,lm,failureB,mfee,sumJ,yu,bounde,capJ]
 ·have sumJ:=payJ ⟨30327891759624478586617128960,30327891759624478586617128960,-35574272000108234429878892544,8105618492873282285834539872,20786400805031908790348704928,-28892019297905191076183244800,-4852385979751417481436056736,0,813044624854599346614904098,45033022369317535979142912000,676033674351216631284367360,-7112810977902223122806452224,-12431071600183353123799067472,1352067348702433262568734720,1210740534312679698256396392,32356991398855002742631248,6059937596724117433784294⟩ 1194916682147682018057661302 133499478739730078647780851 ⟨by decide,by decide,by decide,wideB128d⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  by_cases yes7 : 1127994428699520-3561182000*(x 1)-98640400*(back+boost)-1813420525*(x 4)-3047282880*(x 5)+4434357795*(x 6)-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0
  ·exact .inl yes7
  have no7:=le_of_not_gt yes7
  right
  linarith only[u0,b.p9,b.p14,b.p15,b.sn,b.ha,b.hb,b.r4,band.mn,band.cc,band.xx,fee,jn,lm,gn,failureB,mfee,sumJ,no7,boundd,capJ]
 ·have sumJ:=payJ ⟨65139127259904,60180629249280,-70167762608896,12036975405080,44974684268520,-57011659673600,-12314768872680,0,3794333761590,84220738755840,1326638673920,-13604539541120,-22397936172735,0,1153437931395,834090361810,610790645565⟩ 1246320281475 0 ⟨by decide,by decide,by decide,wideB128z⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  right
  linarith only[u0,b.p9,b.p14,b.p15,b.sn,b.ha,b.hb,b.r4,band.mn,band.cc,band.xx,fee,jn,lm,failureB,mfee,sumJ,yu,bounde,capJ]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG12863x217:MixRules62 .psi 128 ⟨29366169488,29366169488,-29999997000,5409195738,19455161349,-24864341086,-4228296577,0,646794100,30000005000,621681476,1751694716,-10664972593,100,1080633435,0,0⟩ 1057074142:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j7,f5,g1⟩|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
  ·rcases mix with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q2,j7,j6]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q2,j7,j6,f2]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
  ·rcases h.fix with q3|⟨q3,q8,j3⟩
   ·rcases mix with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,rb,ez,ezr,q2,q3,q4,q5]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j0⟩|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[q5,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q4,q6,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q3,q4,q9,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,q6]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[q5,q6]
      ·rcases h.zero67 with j9|j9|j9|⟨j9,f7⟩|j9|j9|j9
       ·linarith only[q3,j9]
       ·linarith only[q5,j9]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,q2,q3,q4,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.limit,ut,ezr,erz,q2,q3,q4,q6,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,q9,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,f7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,q6,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,q9,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,q6,j9]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,q6,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,q9,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,q9,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
      ·rcases h.zero67 with j9|j9|j9|⟨j9,f7⟩|j9|j9|j9
       ·linarith only[q3,j9]
       ·linarith only[q5,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,q6,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,q6,f7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.cz,ut,erz,q2,q3,q4,j1,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,q6,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,q9,q6,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,q2,q3,q4,q9,j1]
     ·rcases h.noGPay with q6|⟨q6,j0⟩|q6
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q6]
      ·linarith only[q3,q6]
      ·rcases h.zero67 with j9|j9|j9|⟨j9,f7⟩|j9|j9|j9
       ·linarith only[q3,j9]
       ·linarith only[q5,j9]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q4,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q4,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,f7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q3,q4,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q3,q4,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q2,q3,q4,j1,j9]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q3,q4,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q2,q3,q4,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q3,q4,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
     ·rcases h.noGPay with q6|⟨q6,j0⟩|q6
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q6]
      ·linarith only[q3,q6]
      ·rcases h.zero67 with j9|j9|j9|⟨j9,f7⟩|j9|j9|j9
       ·linarith only[q3,j9]
       ·linarith only[q5,j9]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q4,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q4,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,f7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q2,q3,q4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j9]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q2,q3,q4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f4⟩|j4|j4|j4
        ·linarith only[q3,j4]
        ·linarith only[q5,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j9,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q3,q4,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q3,q4,j4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,ut,rb,ez,ezr,hz.hw,q2,q3,q4,q7]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.cz,h.pay.floor,re,ue,ezr,erz,az,hz.hw,q2,q8,q4,q5]
     ·linarith only[h.q.hc,h.q.hL,h.pay.floor,re,ue,ezr,erz,az,hz.hw,q2,q8,q4,q5,q9]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q3]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,erz,q2,q4,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases mix with ⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8,g0⟩|⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,q2,q3,q5,j0]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q3,q4,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,q2,q0,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,q2,q0,q7,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q3,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q3,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q3]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,ur,erz,q2,q4,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases mix with ⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8,g0⟩|⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,av,ur,erz,q2,q3,q5,j0]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q3,q4,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,q2,q0,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,re,ut,erz,q2,q0,q7,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q3,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases mix with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1,f1⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q3,j5,q5]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
  ·rcases mix with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[q2,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q8,j3]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
    ·rcases h.fix with q1|⟨q1,q5,q9⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
      ·linarith only[h.q.hv.1,ez,kwz,q3,q6]
      ·linarith only[hz.hw,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,h.cz,h.pay.pos,ut,az,q8,q0,q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,av,uk,kwz,q3,q8,q0,q1,q9]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,q3,q8,q0,f3,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7,f5⟩|⟨q2,j7,f5⟩|⟨q2,j7⟩
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,q3,q4]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,q2,q3,q7]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q3,q4]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q3,q7]
    ·linarith only[q2,q0]
    ·linarith only[q2,q0]
  ·rcases hf with q3|q3
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,q2,q3,q9]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,q2,q3,q0,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,q2,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,q2,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q3,q9]
     ·linarith only[q2,q1]
     ·linarith only[q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q2,q3,q0,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q2,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
     ·rcases costs53 mix hp with ⟨q6,j0⟩|⟨q6,j0,j2⟩|⟨q6,j0,j2⟩|⟨q6,j0⟩
      ·linarith only[q2,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q2,q3,q1,q5,j2]
      ·linarith only[q2,q6]
      ·linarith only[q2,q6]
  ·rcases id hp with q3|⟨q3,q8⟩|q3
   ·linarith only[q2,q3]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q4]
    ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,q2,q8,q7]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q4]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,q3,q4]
  ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q8]
   ·linarith only[q2,q3]
   ·linarith only[h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,q2,q8]
  ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩
   ·linarith only[q2,q3]
   ·linarith only[q2,q8]
   ·linarith only[q2,q3]
   ·linarith only[h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,q2,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.pole.1;have y4:=h.pay.pos;have y5:=h.q.he.1;have y8:=h.q.hv.1;have o0:=h.q.hc;have o2:=h.q.hi;have o4:=h.q.ha;have o7:=h.cz;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,hL,q3,q1,q5]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q0,q5,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q0,q5,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q0,q1,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,hL,wax0,q0,q5]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q0,q5,j1]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q0,q5,j1]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q0,q1,q9]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,hL,q3,q6,j0]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q1,j0,j8]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q1,j0,j8]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q1,q6,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,hL,q3,q6,j0]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q1,j0,j8]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q1,j0,j8]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q1,q6,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q0,q1,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q0,q1,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,q5]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,wax1,q0,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q0,q1,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,q5]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,wax1,q0,j1]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,wax1,q0,j1]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q0,q1,q9]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax1,q3,q6,j0]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax1,q3,q6,j8]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,wax1,q1,j8]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q1,q6,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax1,q3,q6,j0]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax1,q3,q6,j8]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,wax1,q1,j8]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q1,q6,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q0,q1,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q0,q1,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,q5]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q0,q1,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,q5]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax1,q3,q1,j1]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q0,q1,q9]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax1,q3,q6,j0]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax1,q3,q6,j8]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,wax1,q1,j8]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q1,q6,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax1,q3,q6,j0]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax1,q3,q6,j8]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,ie,hs,g0x0,wax1,q3,q0,j8]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,ie,hs,g0x0,q3,q0,q6,j2]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q0,q1,j2]
      ·rcases eqn2 with ⟨q6,j0⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2⟩
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[hg,q4,q6]
       ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q0,q1,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q3,q1,q5]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q3,q1,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q3,q1,j1]
      ·linarith only[o0,y5,o2,o4,o9,t0,o7,y4,ut,av,ur,hs,rv,lmu2,g0x0,q3,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q3,q1,q5]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q3,q1,j1]
      ·linarith only[o0,y5,o2,y8,o4,o9,t0,o7,y4,y0,av,hg,hs,wax0,q3,q1,j1]
      ·linarith only[o0,y5,o2,o4,o9,t0,o7,y4,ut,av,ur,hs,rv,lmu2,g0x0,q3,q9]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q3,q1,q5]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q3,q1,j1]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q3,q1,j1]
      ·linarith only[o0,y5,o2,o4,o9,t0,o7,y4,ut,av,ur,hs,rv,lmu,g0x0,q0,q9]
     ·rcases eqn2 with ⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q3,q1,q5]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q3,q1,j1]
      ·linarith only[o0,o2,o9,t0,o7,y4,y0,ut,uv,hg,ie,hs,wax0,q3,q1,j1]
      ·linarith only[o0,y5,o2,h.q.hr,o9,t0,o7,y4,y0,ur,hs,rv,g0x0,wax0,q9]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·linarith only[y5,o2,y8,o4,o9,t0,o7,y4,y0,av,cm,hs,hL,lmu2,g0x0,y2,q3]
   ·linarith only[y5,o2,o9,t0,o7,y4,ut,ur,cm,ie,hs,rv,lmu2,g0x0,y2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,j3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
     ·rcases step53 k (69) with q1|q1
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·rcases step53 i (0) with q6|q6
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q0,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,ut,av,hg,ie,high.eq,wax0,q8,q1,q6]
     ·rcases h.uCases with q1|⟨q1,q5,q9,j1,f1⟩
      ·rcases h.highCash64 high with ⟨q6,j0⟩|q6|⟨q6,j0,j2,j8⟩|⟨q6,j0,j2,j8⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,q8,q0,q1,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,q8,q0,q1,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,q8,q1,j0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,q8,q5,q9]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,j6]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3⟩|⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3⟩|⟨q3,q8,j3,_⟩|⟨q3,q8⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases step53 r (89) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,j3,q0]
     ·rcases h.vCases with q1|⟨q1,q5,q9,j1,f1,f8⟩
      ·rcases h.uCases with q6|⟨q6,j0,j2,j8,g0⟩
       ·rcases step53 a (0) with j9|j9
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,j3,q0,q1,q6,j9]
        ·rcases step53 k (83) with j4|j4
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,j3,q0,q6,j9,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,j3,q1,q6,j9,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,j3,q1,j0,j2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,j3,q1,q5,f8]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q4,q9]
      ·linarith only[wax0,q1]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
      ·rcases step53 p (373) with q6|q6
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q8,j6,q1,q6]
       ·linarith only[h.q.hc,h.q.ha,h.cz,ut,hg,lm,high.eq,high.w2,wax0,wax1,q3,j3,q7,q1,q6]
      ·linarith only[h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,q3,q8,j3,j6,q7,q1]
     ·linarith only[wax0,q0]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
     ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,q3,q8,j6,q0,q9]
      ·linarith only[wax0,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q3,q8,j6,q7]
     ·linarith only[wax0,q0]
    ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q3,q8,j6,q7]
     ·linarith only[wax0,q0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·linarith only[q3,q0]
      ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,q4,q5]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,q3,q8,j6,q4]
     ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
      ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,q3,q8,j6,q0,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q3,q8,j6,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q3,q8,j6,q4]
    ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6⟩|⟨q3,q8,j3,j6,f2⟩|⟨q3,q8,j3,j6,f2⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·linarith only[q3,q0]
      ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,q4,q5]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,ge8,q3,q8,j6,q4]
     ·rcases h.vCases with q0|⟨q0,q4,q7,j5,f0,f3⟩
      ·rcases extra with ⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j1⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,ge8,q3,q8,j6,q0,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q3,q8,j6,q4]
     ·rcases extra with ⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q3,q8,j6,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q3|⟨q3,q8⟩|q3
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y2,q3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y2,q3,q8]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,f0⟩|⟨q0,q4,q7,j5,f0⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,q3,q5]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y2,q3,q0,q4,j5]
    ·rcases h.vCases with q1|⟨q1,q5,q9,j1,f1,f8⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y2,q3,q0,q4,j5,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q7,q1,q5]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q3,q0,q4,j5]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q3,q0,q4,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q3|⟨q3,q8,j3⟩|q3
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y2,q3]
   ·linarith only[h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y2,q3,q8]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
