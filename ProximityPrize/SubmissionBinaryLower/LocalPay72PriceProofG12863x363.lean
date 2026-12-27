import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalhighB128e
import ProximityPrize.SubmissionBinaryLower.LocalhighB128d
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
theorem pay72PriceProofG12863x355:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ 514326852:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,f5,g5⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·rcases mix with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,kwz,q2,q7,f5,g5,j8]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,kwz,q2,q7,f5,g5,j8,f6]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
  ·rcases h.fix with q1|⟨q1,j0,j3⟩
   ·rcases mix with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0,g1⟩|⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
    ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q0]
     ·linarith only[q1,q0]
     ·rcases h.zeros60 with ⟨q5,q8⟩|⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩
      ·linarith only[q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q6,q0,q8]
      ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f1⟩|j4|j4|j4
       ·linarith only[q1,j4]
       ·linarith only[q8,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j2,j6,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.floor,ut,erz,q2,q7,q1,q6,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q7,q6,j4,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j2,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j4]
      ·rcases h.zero67 with j4|j4|j4|⟨j4,f1⟩|j4|j4|j4
       ·linarith only[q1,j4]
       ·linarith only[q8,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j4,f1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,erz,q2,q7,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j2,j6]
      ·rcases h.zero67 with j4|j4|j4|⟨j4,f1⟩|j4|j4|j4
       ·linarith only[q1,j4]
       ·linarith only[q8,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,f1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,erz,q2,q7,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
      ·rcases h.zero67 with j4|j4|j4|⟨j4,f1⟩|j4|j4|j4
       ·linarith only[q1,j4]
       ·linarith only[q8,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q7,q6,q9,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,f1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,erz,q2,q7,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9]
    ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q0]
     ·linarith only[q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,ut,erz,az,q2,q7,q1,q6,j5,q0]
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,h.pay.floor,ezr,erz,q2,q7,q6,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.pay.floor,ezr,erz,q2,q7,q6,q4,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
  ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,q2,q7,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,av,ezr,erz,az,q2,q7,q1,q4,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q1,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q7,q1,q3,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q7,q1,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q2,q7,q3,j5,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q1,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q1,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
  ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,q2,q7,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,av,ezr,erz,az,q2,q7,q1,q4,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q1,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q7,q1,q3,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q7,q1,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q2,q7,q3,j5,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q1,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q1,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
  ·rcases mix with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·rcases h.fix with q3|⟨q3,q6,j5⟩
    ·rcases h.neg hz with q0|⟨q0,q4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
      ·linarith only[h.q.hv.1,ez,kwz,q2,q5]
      ·rcases h.vCases with j4|⟨j4,f1,f4,f7,g7,g3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,q7,q1,j0,j3,q3,q5,j4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j4
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,q2,q7,j0,j3,q0,j4,f7,g3,ve]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
      ·linarith only[h.q.he.2,h.q.hv.1,q2,q4,q5]
      ·rcases h.vCases with j4|⟨j4,f1,f4,f7,g7,g3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,kwz,q7,q1,j0,j3,q3,q0,q5,j4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j4
        rcases splitGap53 h.q.hp (by decide) (16) with q9|q9
        ·linarith only[q2,q4,j4,ve,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,q7,q1,j0,j3,q0,j4,g3,q9]
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases h.uCases with q5|⟨q5,q8,j2,j6,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with j4|j4
       ·linarith only[h.q.hv.1,ez,kwz,q2,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,q7,q1,j0,j3,q3,q6,q5,j4]
      ·rcases splitGap53 h.q.hp (by decide) (15) with j4|j4
       ·linarith only[h.q.hv.1,ez,kwz,q2,j4]
       ·rcases step53 T (10) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,q2,q7,j0,j3,q6,q4,q5,j2,q9]
        ·rcases h.neg hz with j7|⟨j7,f8⟩
         ·rcases splitGap53 h.modT (by decide) (2) with f9|f9
          ·linarith only[um,q9,f9]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,q2,q7,j0,j3,q6,q5,j7,f9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,um,q7,q1,j0,j3,q6,q4,j2,j4,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,ut,uv,uk,ez,kwz,q2,q7,j0,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kwz,q7,q1,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f5⟩|⟨q2,q7,f5⟩|⟨q2,q7⟩
  ·rcases h.fix with q1|⟨q1,j0,j3⟩
   ·rcases hf with q3|q3
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·rcases step53 p (5069) with q5|q5
      ·rcases step53 w (-1286) with j4|j4
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,ie,q5,j4]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,cm,q7,q1,q3,q4,j4,q9]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,cm,hg,q7,q1,q3,q4,q9]
      ·rcases step53 w (-1286) with j4|j4
       ·rcases h.bucket hg with q9|⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2⟩
        ·rcases step53 p (5073) with j7|j7
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f9|f9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,q7,q1,q4,q9,j7,f9]
          ·linarith only[h.q.hv.1,h.q.hv.2,ut,lf,q1,j4,j7,f9]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f9|f9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,lf,q7,q1,q4,q9,f9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,hg,lf,q7,q1,q3,q4,j4,f9]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,lf,q7,q1,q3,q4,q9,f2]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,lf,q7,q1,q3,q4,q9,f2]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,lf,q7,q1,q3,q4,q9,f2]
       ·rcases h.vCases with q9|⟨q9,f2,y1,y3,y4,y0⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j7|j7
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,cm,q7,q1,q3,q4,q5,j4,q9,j7]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,ut,cm,hg,q7,q1,q3,q4,q5,q9,j7]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,uk,cm,hg,lf,q7,q1,q3,q4,q9,f2,y0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,q7,q3,q0,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q2,q7,q3,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q2,q7,q3,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases hf with q3|q3
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.floor,um,av,uk,cm,hg,q7,j0,j3,q3,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,q7,q1,j0,q3,q0,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,q2,q7,q1,j0,q3,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,q2,q7,q1,j0,q3,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
  ·rcases hf with q1|q1
   ·rcases h.far1 hg more q2 with q3|q3
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q2,q7,q1,q3,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q2,q7,q1,q3,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q2,q7,q1,q0,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q2,q7,q1,q0,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
   ·rcases h.far1 hg more q2 with q3|q3
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q2,q7,q1,q3,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q7,q1,q3,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q7,q1,q0,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q7,q1,q0,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
  ·rcases id hp with q1|⟨q1,j0⟩|q1
   ·linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩
    ·linarith only[q2,q3]
    ·linarith only[q2,q6]
    ·rcases hf with q0|q0
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q2,f5,j0,j5,q0]
     ·rcases h.vCases with q5|⟨q5,q8,j2,j6,g0,g6⟩
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,av,cm,hg,ef,her,q2,f5,j0,j5,q0,q5]
      ·rcases step53 r (129) with j4|j4
       ·linarith only[hg,q1,q0,q8,j6,j4]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,q2,f5,j0,j5,q0,q5,q8,g6,j4]
    ·linarith only[q1,q3]
   ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·linarith only[q1,q6]
    ·linarith only[q1,q3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,f5,q1,q6]
  ·rcases costs53 mix hp with ⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩
   ·linarith only[q2,q1]
   ·linarith only[q2,j0]
   ·linarith only[q2,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q2,f5,j0]
  ·rcases costs53 mix hp with ⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩
   ·linarith only[q2,q1]
   ·linarith only[q2,j0]
   ·linarith only[q2,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q2,q7,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pole.1;have y9:=h.pay.pos;have o1:=h.q.he.2;have o4:=h.q.hc;have o6:=h.q.hi;have o8:=h.q.ha;have t1:=h.cz;have t3:=h.b0;have t4:=h.so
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
   ·rcases nu2 with q1|q1
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,hL,hX,wax1,q1,q0,q4]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,q3,q4,j1,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,q3,q4,j1,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,q3,q0,q4,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,hL,hX,wax0,wax1,q3,q4]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,q3,q4,j1,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,q3,q4,j1,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,q3,q0,q4,j1]
    ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,hL,hX,wax1,q1,q5,q8]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,q0,q8,j2,j6]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,q0,q8,j2,j6]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,q0,q5,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,hL,hX,wax1,q1,q5,q8]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,q0,q8,j2,j6]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,q0,q8,j2,j6]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,q0,q5,q8,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,q3,q0,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,q3,q0,q8,j2]
   ·rcases nu2 with q1|q1
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,q4]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax3,q3,j1,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax3,q3,q0,q4,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,q4]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax2,wax3,q3,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax3,q3,j1,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax3,q3,q0,q4,j1]
    ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax1,wax2,wax3,q1,q5,j6]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax3,q0,j2,j6]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax3,q0,q5,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax1,wax2,wax3,q1,q5,j6]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax3,q0,j2,j6]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax3,q0,q5,q8,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax3,q3,q0,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax3,q3,q0,q8,j2]
   ·rcases nu2 with q1|q1
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,q4]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax3,q3,q0,q4,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,q4]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax1,wax2,wax3,q1,q0,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax3,q3,q0,q4,j1]
    ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax1,wax2,wax3,q1,q5,j6]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax2,wax3,q0,j6]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax3,q0,q5,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax1,wax2,wax3,q1,q5,j6]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hk,g0x0,wax1,wax2,wax3,q1,q3,j6]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hk,g0x0,wax3,q1,q3,q5,q8,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax3,q3,q0,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax3,q3,q0,q8,j2]
   ·rcases nu2 with q1|q1
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax2,q1,q0,q4]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,av,ue,hg,hk,rv,lmu2,xmu2,wax2,q1,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax2,q1,q0,q4]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o1,o6,o8,t3,t4,t1,y9,y5,un,av,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,av,ue,hg,hk,rv,lmu2,xmu2,wax2,q1,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax2,q1,q0,q4]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,av,ue,hg,hk,rv,lmu,xmu,wax2,q3,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax2,q1,q0,q4]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,un,uv,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·rcases h.vCases with q5|⟨q5,q8,j2,j6,g0,g6⟩
       ·linarith only[o4,o6,h.q.hr,h.q.hK,t1,y9,y5,ur,ue,hk,g0x0,wax0,wax1,wax2,j1,q5]
       ·have vr:=hv q5
        rcases nearDiv53 nuq2 with j4|⟨j4,f1⟩
        ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,hk,g0x0,wax0,wax1,wax2,q1,j1,q5,g6,j4]
        ·rcases nearDiv53 nuq with q9|⟨q9,f2⟩
         ·linarith only[o4,o1,o6,t3,t4,t1,y9,y5,hk,g0x0,wax0,wax1,wax2,q3,j1,q5,g6,q9]
         ·rcases splitGap53 h.q.hp (by decide) (0) with j7|j7
          ·linarith only[o1,vr,j7]
          ·linarith only[o4,o6,t3,t4,t1,y9,y5,ie,hk,g0x0,wax0,wax1,wax2,j1,q5,g6,j7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q3|q3
    ·linarith only[o1,o6,o8,t3,t4,t1,y9,y5,un,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,q1,q3]
    ·linarith only[o1,o6,t3,t4,t1,y9,y5,un,uv,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,q1,q3]
   ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[o1,o6,t3,t4,t1,y9,y5,un,av,cm,ie,hk,lmu,xmu,g0x0,y2,y,q1,q3,q0]
     ·linarith only[o1,o6,t3,t4,t1,y9,y5,un,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,q1,q3,q0]
    ·rcases nu with q0|q0
     ·linarith only[o1,o6,t3,t4,t1,y9,y5,un,av,ue,cm,hk,rv,lmu,xmu,g0x0,y2,y,q6,q0]
     ·rcases h.bucket hg with q5|⟨q5,q8⟩|⟨q5,q8⟩|⟨q5,q8⟩
      ·linarith only[g0x0,q5]
      ·linarith only[o1,o6,t3,t4,t1,y9,ut,uv,ue,hk,rv,xmu2,g0x0,y2,y,q3,q6,q0,q8]
      ·rcases h.vCases with j4|⟨j4,f1,f4,f7,g7,g3⟩
       ·rcases nearDiv53 nuq with q9|⟨q9,f2⟩
        ·linarith only[o1,o6,t3,t4,t1,y9,um,ut,hk,xmu2,y2,y,q3,q6,q0,q5,q8,j4,q9]
        ·linarith only[o6,h.q.hr,h.q.hK,t1,y9,y5,ur,ue,hk,xmu,y2,y,q6,q5,q8,j4,q9,f2]
       ·have vr:=hv j4
        rcases nearDiv53 nuq with q9|⟨q9,f2⟩
        ·linarith only[o1,o6,t3,t4,t1,y9,y5,hk,xmu2,y2,y,q3,q6,q0,q5,q8,j4,g3,q9]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j7|j7
         ·linarith only[o1,vr,j7]
         ·linarith only[o6,t3,t4,t1,y9,y5,ie,hk,xmu,y2,y,q6,q5,q8,j4,g3,q9,f2,j7]
      ·linarith only[o1,o6,t3,t4,t1,y9,ut,uv,ue,cm,hk,rv,xmu2,y2,y,q3,q6,q0,q8]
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
   ·rcases extra with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3,_⟩|⟨q1,j0⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3,_⟩|⟨q1,j0⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,j0]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3,_⟩|⟨q1,j0⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j8]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3,_⟩|⟨q1,j0⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·linarith only[q1,q3]
     ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,j1]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·rcases step53 p (373) with q0|q0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q1,j0,j3,j8,j5,q0]
      ·rcases h.vCases with q5|⟨q5,q8,j2,j6,g0,g6⟩
       ·rcases step53 k (106) with j4|j4
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,lm,high.w2,g0x0,wax0,wax1,wax2,q1,j3,j5,q0,j4]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q1,j3,j8,j5,q5,j4]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j8,j5,q5,q8,g6]
     ·linarith only[wax0,q3]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
     ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j0,j8,q3,j1]
      ·linarith only[wax0,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,q6]
    ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j0,j8,j5]
     ·linarith only[wax0,q3]
    ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j0,j8,j5]
     ·linarith only[wax0,q3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
     ·rcases h.cash67 with q3|⟨q3,q6⟩
      ·linarith only[q1,q3]
      ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q4]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q1,j3,j8,q6]
     ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
      ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,y7,q1,j0,j8,q3,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,q6]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,j0,j8,q6]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,j0,j8,q6]
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
     ·rcases h.cash67 with q3|⟨q3,q6⟩
      ·linarith only[q1,q3]
      ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q4]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q1,j3,j8,q6]
     ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
      ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax1,ge8,q1,j0,j8,q3,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,q6]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,j0,j8,q6]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,j0,j8,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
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
theorem pay71PriceProofG12863x66y0r11:Rules53 .g 128 ⟨9790651988,9790651988,-9398112841,2061558050,5614646118,-7676203768,-1511907223,0,216897007,8439392424,139567346,30000000200,-3036124951,10,296325392,71139920,181933758⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,f5,g5⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q2,q7,f5,g5]
  ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,q2,q7,q1,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q2,q7,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,j8]
   ·rcases h.zero66 with q3|q3|q3|q3
    ·linarith only[q1,q3]
    ·linarith only[j0,q3]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q2,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q3,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q2,q7,j8,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q0]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,ezr,erz,q2,q7,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,ue,erz,q2,q7,q3,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.pole.1,ut,erz,q2,q7,j8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,ue,erz,q2,q7,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q2,q7,q3,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,re,ut,ue,erz,q2,q7,j3,j8]
   ·rcases h.noGPay with q3|⟨q3,q6⟩|q3
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q3]
    ·linarith only[q1,q3]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q2,q7,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q2,q7,j8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q2,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q2,q7,q0]
   ·rcases h.zero67 with q3|q3|q3|⟨q3,q6⟩|q3|q3|q3
    ·linarith only[q1,q3]
    ·linarith only[j0,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q2,q7,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q2,q7,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q2,q7,j8,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q2,q7,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q2,q7,q3]
  ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,q2,q7,q1,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q2,q7,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q7,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,re,ut,ue,erz,q2,q7,j3,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q2,q7,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q7,j8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,rb,ez,erz,q2,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kwz,q2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f5⟩|⟨q2,q7,f5⟩|⟨q2,q7⟩
  ·rcases hf with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,cm,hg,ie,lf,q7,q1,q3]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q5|q5
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,un,uk,ie,lf,q7,q3,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,uk,ie,q7,q3,q0,q5]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,uk,ie,lf,q7,q1,q0,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,ie,lf,q7,q1,q0,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lf,q7,q1,q0,q4]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,q7,q1]
  ·rcases hf with q1|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q2,q7,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q7,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,q2,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,q2,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,q2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pole.1;have y9:=h.pay.pos;have o0:=h.q.he.1;have o4:=h.q.hc;have o6:=h.q.hi;have t1:=h.cz;have t3:=h.b0;have t4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[o4,o0,o6,h.q.ha,t3,t4,t1,y9,y5,ut,av,hg,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[o4,o6,h.q.hv.2,t3,t4,t1,y9,y5,ut,hg,ie,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[o4,o0,o6,h.q.hv.1,h.q.ha,t3,t4,t1,y9,y5,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o4,o6,h.q.hv.2,t3,t4,t1,y9,y5,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[o4,o0,o6,h.q.ha,t3,t4,t1,y9,y5,ut,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o4,o6,h.q.hv.2,t3,t4,t1,y9,y5,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·linarith only[o4,o6,t3,t4,t1,y9,y5,un,ur,ue,ie,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[o0,o6,h.q.ha,t3,t4,t1,y9,y5,ut,av,cm,hs,hL,hX,lmu,g0x0,y,q1]
   ·linarith only[o0,o6,h.q.hs,t3,t4,t1,y9,y5,ut,cm,hs,rv,lmu,xmu,g0x0,y,q1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
    ·rcases step53 k (69) with q3|q3
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3]
     ·rcases step53 i (0) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,un,ut,hg,ie,high.eq,wax0,wax1,q3,q0]
    ·rcases h.highCash64 high with ⟨q3,q6⟩|q3|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax1,q1,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,q1,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,wax0,wax1,q6]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j5]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
     ·rcases step53 a (0) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax0,wax1,wax2,q1,q3,q0]
      ·rcases step53 k (83) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,hg,ie,high.eq,wax1,wax2,q1,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q3,q0,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,q3,q6,g2]
   ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,j0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j0,j8,q3,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,j3,q3,q0]
     ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j0,j8,q3,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j8,q3,q0,q4,g4]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,j0,q3,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j0,j8,q3,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j0,j8]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j0,j8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax0,y7,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,j0,j8]
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax1,ge8,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,ge8,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,j0,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q1|⟨q1,j0⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,q1,j0]
   ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0,g1⟩|⟨q3,q6,j5,f0,g1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q3,q6]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q0|q0
     ·rcases step53 r (170) with q5|q5
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,q6,q5]
      ·rcases h.vCases with j4|⟨j4,f1,f4,f7,g7,g3⟩
       ·rcases step53 p (194) with q9|q9
        ·rcases step53 k (181) with j7|j7
         ·linarith only[h.q.hL,h.q.hX,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,q1,j5,f0,q0,q5,j4,j7]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,yn,ya,high.eq,g0x0,g0x1,y,f0,q0,j4,q9,j7]
        ·linarith only[h.q.hL,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,q1,j5,q0,q5,j4,q9]
       ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,q0,j4,f1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,q1,q6,j5,f0,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
     ·rcases step53 k (181) with q5|q5
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,q1,q6,q0,q5]
      ·rcases step53 p (192) with j4|j4
       ·rcases step53 w (341) with q9|q9
        ·linarith only[h.q.he.2,high.eq,g0x0,q1,j5,f0,q0,q5,j4,q9]
        ·rcases h.highCash64 high with ⟨j7,f8⟩|j7|⟨j7,f8,g8,g9⟩|⟨j7,f8,g8,g9⟩
         ·linarith only[q3,j7]
         ·linarith only[h.q.he.2,lm,high.eq,g0x0,q6,q0,q9,j7]
         ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,q1,q6,q0,q9,g8,g9]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q0,q5,f8,g9]
       ·rcases step53 r (170) with q9|q9
        ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,q6,q9]
        ·rcases step53 w (341) with j7|j7
         ·rcases step53 p (194) with f9|f9
          ·linarith only[h.q.he.2,high.eq,g0x0,q1,j5,f0,q0,q5,j7,f9]
          ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,j5,q0,q5,q9,j7,f9]
         ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q6,q0,q5,j4,j7]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q0,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q6,f0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q6,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,j0,j3⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,lm,high.w2,g0x0,g0x1,y,q1,j0,j3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay72PriceProofG12863x71tr0:Rules53 .g 128 ⟨9583045568,9790651988,-9398112841,2049180654,5627023514,-7676203768,-1518308598,0,221065909,9398115961,139567346,40000000200,-3035199143,10,297019635,67925553,182593794⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,f5,g5⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q2,q7,f5,g5]
  ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,q2,q7,q1,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q2,q7,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,j8]
   ·rcases h.zero66 with q3|q3|q3|q3
    ·linarith only[q1,q3]
    ·linarith only[j0,q3]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q2,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q3,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q2,q7,j8,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q0]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q2,q7,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ue,erz,q2,q7,q3,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,erz,q2,q7,j8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ue,erz,q2,q7,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q2,q7,q3,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ue,erz,q2,q7,j3,j8]
   ·rcases h.noGPay with q3|⟨q3,q6⟩|q3
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q3]
    ·linarith only[q1,q3]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q2,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q2,q7,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q2,q7,j8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q2,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q0]
   ·rcases h.zero67 with q3|q3|q3|⟨q3,q6⟩|q3|q3|q3
    ·linarith only[q1,q3]
    ·linarith only[j0,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q2,q7,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q2,q7,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q2,q7,j8,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q2,q7,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,q3]
  ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,q2,q7,q1,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q2,q7,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q2,q7,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q7,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ue,erz,q2,q7,j3,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q2,q7,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q7,j8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,rb,ez,erz,q2,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f5⟩|⟨q2,q7,f5⟩|⟨q2,q7⟩
  ·rcases hf with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hK,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,cm,hg,ie,lf,q7,q1,q3]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q5|q5
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pole.1,un,uv,ie,lf,q7,q3,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,ie,q7,q3,q0,q5]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lf,q7,q1,q0,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,ie,lf,q7,q1,q0,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lf,q7,q1,q0,q4]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q2,q7,q1]
  ·rcases hf with q1|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q2,q7,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,q7,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,q2,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q2,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pole.1;have y9:=h.pay.pos;have o0:=h.q.he.1;have o4:=h.q.hc;have o6:=h.q.hi;have t1:=h.cz;have t3:=h.b0;have t4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[o4,o0,o6,h.q.ha,t3,t4,t1,y9,y5,ut,av,hg,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[o4,o6,h.q.hv.2,t3,t4,t1,y9,y5,ut,hg,ie,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[o4,o0,o6,h.q.hv.1,h.q.ha,t3,t4,t1,y9,y5,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o4,o6,h.q.hv.2,t3,t4,t1,y9,y5,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[o4,o0,o6,h.q.ha,t3,t4,t1,y9,y5,ut,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o4,o6,h.q.hv.2,t3,t4,t1,y9,y5,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·linarith only[o4,o6,t3,t4,t1,y9,y5,un,ur,ue,ie,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[o0,o6,h.q.ha,t3,t4,t1,y9,y5,ut,av,cm,hs,hL,hX,lmu,g0x0,y,q1]
   ·linarith only[o0,o6,h.q.hs,t3,t4,t1,y9,y5,ut,cm,hk,rv,lmu,xmu,g0x0,y,q1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
    ·rcases step53 k (69) with q3|q3
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3]
     ·rcases step53 i (0) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,un,ut,hg,ie,high.eq,wax0,wax1,q3,q0]
    ·rcases h.highCash64 high with ⟨q3,q6⟩|q3|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax1,q1,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,q1,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,wax0,wax1,q6]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j5]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
     ·rcases step53 a (0) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax0,wax1,wax2,q1,q3,q0]
      ·rcases step53 k (83) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,hg,ie,high.eq,wax1,wax2,q1,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q3,q0,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,q3,q6,g2]
   ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,j0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j0,j8,q3,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,hg,lm,high.w2,wax0,wax1,wax2,q3,q0]
     ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
      ·rcases step53 p (399) with q5|q5
       ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,j0,j8,q3,q0,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j0,q3,q0,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j8,q3,q0,q4,g4]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,j0,q3,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j0,j8,q3,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j0,j8]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j0,j8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,j0,j8]
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,j0,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,j0,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q1|⟨q1,j0⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,q1,j0]
   ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0,g1⟩|⟨q3,q6,j5,f0,g1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q3,q6]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q0|q0
     ·rcases step53 r (170) with q5|q5
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,q6,q5]
      ·rcases h.vCases with j4|⟨j4,f1,f4,f7,g7,g3⟩
       ·linarith only[h.q.hL,h.q.hX,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,q1,j5,f0,q0,q5,j4]
       ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,q0,j4,f1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,q1,q6,j5,f0,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
     ·rcases step53 k (181) with q5|q5
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,q1,q6,q0,q5]
      ·rcases step53 e (0) with j4|j4
       ·linarith only[h.q.hi,q6,q0,j4]
       ·rcases step53 p (192) with q9|q9
        ·rcases step53 w (341) with j7|j7
         ·linarith only[h.q.he.2,high.eq,g0x0,q1,j5,f0,q0,q5,q9,j7]
         ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,f0,q0,q5,j4,j7]
        ·rcases step53 r (170) with j7|j7
         ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,q6,j7]
         ·rcases step53 w (341) with f9|f9
          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,f0,q0,q5,j7,f9]
          ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q0,q5,j4,q9,f9]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q0,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q6,f0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q6,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,j0,j3⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,lm,high.w2,g0x0,g0x1,y,q1,j0,j3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

/-- The middle range is constrained by the high-multiplicity branch or the total mass bound. -/
theorem highBands128 {z y j c x : ℚ} (band : Band53 128 z y j c x) (lo : 2304 ≤ y)
    (hi : y < 8448) : 2*j+1370 ≤ y := by
 rcases band.strong128 rfl with a|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨_,a,_⟩|a
 all_goals first | exact a | linarith only[lo,a] | skip
 rcases (band.envelope128 rfl).2.2 with h|h|h <;> linarith only[a,h,hi]

theorem highH74G128 {x:ℕ→ℚ} {z ee db dt du ix sl back joint cr xr sr w2 j l g boost:ℚ}
 (b:Base53 x z ee db dt du ix sl back)
 (band:Band53 128 ((x 18 - x 19) / 2) (x 15 - 2 * x 19) joint cr xr)
 (u0:du ≤ db)
 (jn:0 ≤ j)
 (lm:l ≤ x 4)
 (gn:0 ≤ g)
 (failureB:-340868128000+1100000*(x 1)+20000*(back+boost)+3863250*(x 4)+1413000*(x 5)-1336750*(x 6)-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0)
 (gm:g≤db) (cg:2*joint+1370≤x 15-2*x 19)
 (range74:(4 * sr ≤ 21 * (8 * ((x 18 - x 19) / 2) + (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2))) + 12 * 0 ∧
   2 * w2 ≤ 28 * ((x 18 - x 19) / 2) + 5 * (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2)) + 2 * 0 ∧ x 15-2*x 19≤6144) ∨
  (4 * sr ≤ 21 * (8 * ((x 18 - x 19) / 2) + (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2))) + 12 * (8 * ((x 18 - x 19) / 2) + 2 * x 10 - 4 * (x 17 + x 15 - x 19) - 4 * x 14) ∧
   2 * w2 ≤ 28 * ((x 18 - x 19) / 2) + 5 * (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2)) + 2 * (8 * ((x 18 - x 19) / 2) + 2 * x 10 - 4 * (x 17 + x 15 - x 19) - 4 * x 14) ∧ x 15-2*x 19≤8448))
 (jB72:JWitnessB72 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr w2) :
  1127994428699520-3561182000*(x 1)-98640400*(back+boost)-1813420525*(x 4)-3047282880*(x 5)+4434357795*(x 6)-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∨
  1147893392809984-3629052800*(x 1)-97132160*(back+boost)+1369518808*(x 4)-3259896440*(x 5)+4505231208*(x 6)-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0:=by
 by_cases yes7 : 1127994428699520-3561182000*(x 1)-98640400*(back+boost)-1813420525*(x 4)-3047282880*(x 5)+4434357795*(x 6)-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0
 ·exact .inl yes7
 have no7:=le_of_not_gt yes7
 right
 obtain ⟨modeJ,JJ,capJ,payJ⟩:=jB72
 cases modeJ <;> simp only[JFee72] at capJ
 ·have sumJ:=payJ ⟨646202789537579825967048743424,570324067408565213451261338112,-677553120676951501136597771776,131540247888180378770672627200,418326685177026403473751257600,-549866933065206782244423884800,-92481796195937383844126118400,0,20894559623767072327378018157,600113993963190401650602393600,13018143602507730030789672960,-63675734783828597284840017920,-236412149065890930526662531034,0,23504766506766579721487334874,0,3092315509145352819235649438⟩ 13843502521548287503324581286 7875307081806677811911214720 ⟨by decide,by decide,by decide,highB128e⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  rcases range74 with ⟨fee,mfee,yr⟩|⟨fee,mfee,yr⟩
  ·linarith only[u0,b.p8,b.p10,b.p14,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.r0,b.r6,band.cc,fee,jn,lm,gm,failureB,mfee,cg,yr,sumJ,no7,capJ]
  ·linarith only[u0,b.p9,b.p15,b.dn,b.sn,b.hb,b.r4,band.mn,band.cc,fee,jn,lm,gm,failureB,mfee,cg,sumJ,no7,capJ]
 ·have sumJ:=payJ ⟨290631746584563062160654508032,249465784567798023151261992192,-293972794298503648383920979968,68187208048181997219282672888,170512708890880909559808271112,-238699916939062906779090944000,-39017498956758899767110927112,0,6072325790927405406766949256,291440917090134506959959022592,5609758061115358066505011200,-39899836561663779142719078400,-103690414301963516090121347246,13794096100168256850427398226,10328590168319477066426411072,477653972436115512198369760,0⟩ 9754374739189724941777731778 1208421638119455818577101505 ⟨by decide,by decide,by decide,highB128d⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  rcases range74 with ⟨fee,mfee,yr⟩|⟨fee,mfee,yr⟩
  ·linarith only[u0,b.p9,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.r4,b.r6,band.cc,band.xx,jn,lm,gm,failureB,mfee,cg,yr,sumJ,no7,capJ]
  ·linarith only[u0,b.p9,b.p15,b.dn,b.sn,b.hb,b.r4,band.cc,band.xx,jn,lm,gm,failureB,mfee,cg,sumJ,no7,capJ]
 ·have sumJ:=payJ ⟨65139127259904,60180629249280,-70167762608896,12036975405080,44974684268520,-57011659673600,-12314768872680,0,3794333761590,84220738755840,1326638673920,-13604539541120,-22397936172735,0,1153437931395,834090361810,610790645565⟩ 1246320281475 0 ⟨by decide,by decide,by decide,wideB128z⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  rcases range74 with ⟨fee,mfee,yr⟩|⟨fee,mfee,yr⟩
  ·linarith only[u0,b.p9,b.p11,b.p15,b.p16,b.sn,b.ha,b.r3,b.r4,b.r6,band.mn,band.cc,band.xx,fee,jn,lm,failureB,mfee,cg,yr,sumJ,capJ]
  ·linarith only[u0,b.p9,b.p15,b.sn,b.ha,b.hb,b.r4,band.mn,band.cc,band.xx,fee,jn,lm,failureB,mfee,cg,yr,sumJ,capJ]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x363:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ 326579925:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,f5,g5⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·rcases mix with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,q2,q7,f5,g5,j8]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,q2,q7,f5,g5,j8,f6]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
  ·rcases h.fix with q1|⟨q1,j0,j3⟩
   ·rcases mix with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0,g1⟩|⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
    ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q0]
     ·linarith only[q1,q0]
     ·rcases h.zeros60 with ⟨q5,q8⟩|⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩
      ·linarith only[q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q6,q0,q8]
      ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f1⟩|j4|j4|j4
       ·linarith only[q1,j4]
       ·linarith only[q8,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j2,j6,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.floor,ut,ez,erz,q2,q7,q1,q6,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q7,q6,j4,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j2,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j4]
      ·rcases h.zero67 with j4|j4|j4|⟨j4,f1⟩|j4|j4|j4
       ·linarith only[q1,j4]
       ·linarith only[q8,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q7,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q7,q6,j6,f1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q7,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q7,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,q2,q7,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q2,q7,q1,q6,j6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j2,j6]
      ·rcases h.vCases with j4|⟨j4,f1,f4,f7,g7,g3⟩
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·rcases h.zero67plus with j7|j7|j7|j7|⟨j7,f8⟩|j7|j7|j7
         ·linarith only[q1,j7]
         ·linarith only[q8,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
        ·rcases h.zero67plus with j7|j7|j7|j7|⟨j7,f8⟩|j7|j7|j7
         ·linarith only[q1,j7]
         ·linarith only[q8,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,erz,hz.hw,q2,q7,q1,q6,j6,j4,f2,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,f8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·rcases h.zero67plus with j7|j7|j7|j7|⟨j7,f8⟩|j7|j7|j7
         ·linarith only[q1,j7]
         ·linarith only[q8,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,erz,hz.hw,q2,q7,q1,q6,j6,j4,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j4,j7,f8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j7]
        ·rcases h.zero67plus with j7|j7|j7|j7|⟨j7,f8⟩|j7|j7|j7
         ·linarith only[q1,j7]
         ·linarith only[q8,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,erz,hz.hw,q2,q7,q1,q6,j6,j4,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q2,q7,q1,q6,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j7]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j4
        rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q6,j6,j4,f1,g3,ve,vr,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q6,j6,j4,f1,g3,ve,vr,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q6,j6,j4,f1,g3,ve,vr,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q6,j6,j4,f1,g3,ve,vr,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q6,j6,j4,f1,g3,ve,vr,q9]
      ·rcases h.vCases with j4|⟨j4,f1,f4,f7,g7,g3⟩
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q8,q9]
        ·rcases h.zero67plus with j7|j7|j7|j7|⟨j7,f8⟩|j7|j7|j7
         ·linarith only[q1,j7]
         ·linarith only[q8,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,re,ut,hz.hw,q2,q7,q1,q6,j6,j4,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,re,ut,ez,erz,q2,q7,q1,q6,f8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,re,ut,ez,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,re,ut,ez,erz,q2,q7,q1,q6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,re,ut,ez,erz,q2,q7,q1,q6,j7]
        ·rcases h.zero67plus with j7|j7|j7|j7|⟨j7,f8⟩|j7|j7|j7
         ·linarith only[q1,j7]
         ·linarith only[q8,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,erz,hz.hw,q2,q7,q1,q6,j6,j4,f2,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,q9]
        ·rcases h.zero67plus with j7|j7|j7|j7|⟨j7,f8⟩|j7|j7|j7
         ·linarith only[q1,j7]
         ·linarith only[q8,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,erz,hz.hw,q2,q7,q1,q6,j6,j4,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
        ·rcases h.zero67plus with j7|j7|j7|j7|⟨j7,f8⟩|j7|j7|j7
         ·linarith only[q1,j7]
         ·linarith only[q8,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,erz,hz.hw,q2,q7,q1,q6,j6,j4,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q6,q9,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,f8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q2,q7,q1,q6,j6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q2,q7,q1,q6,j7]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j4
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q6,q0,j6,j4,f1,g3,ve,vr]
    ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q0]
     ·linarith only[q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,ut,erz,az,q2,q7,q1,q6,j5,q0]
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,av,erz,az,q2,q7,j3,q6,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,av,erz,az,q2,q7,j3,q6,q4,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
  ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,av,yn,ya,erz,az,q2,q7,j0,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,ur,yn,erz,az,hz.hw,q2,q7,q3,q4,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q1,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q3,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q7,q1,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q2,q7,q3,j5,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
     ·rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.limit,re,ut,ue,ez,q2,q7,q1,q3,f0,q0,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q1,f0,q0,q4,g4,ve,vr,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
    ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
     ·rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.limit,re,ut,ue,ez,q2,q7,q1,q3,f0,q0,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q1,f0,q0,q4,g4,ve,vr,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
  ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,av,yn,ya,erz,az,q2,q7,j0,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5,f0⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,ur,yn,erz,az,hz.hw,q2,q7,q3,q4,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q2,q7,q1,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,q2,q7,q1,q3,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q7,q1,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9,f3⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q2,q7,q3,j5,f0,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
     ·rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.limit,re,ut,ue,ez,q2,q7,q1,q3,f0,q0,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q1,f0,q0,q4,g4,ve,vr,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
    ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
     ·rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.limit,re,ut,ue,ez,q2,q7,q1,q3,f0,q0,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6,g0⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q2,q7,q1,f0,q0,q4,g4,ve,vr,q8]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
  ·rcases mix with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·linarith only[q2,q1]
   ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
     ·rcases h.uCases with q5|⟨q5,q8,j2,j6,g0⟩
      ·rcases h.zeros60 with ⟨j4,f1⟩|⟨j4,f1⟩|⟨j4,f1,f4,f7⟩|⟨j4,f1,f4,f7⟩|⟨j4,f1,f4,f7⟩|⟨j4,f1,f4,f7⟩|⟨j4,f1,f4,f7⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,q7,q1,j0,j3,q3,q0,q5,j4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·rcases step53 w (0) with j7|j7
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,q7,q1,j0,j3,q3,q0,q5,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,q7,q1,j0,j3,q0,q5,f1,q9,j7]
        ·rcases step53 w (0) with j7|j7
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,q7,q1,j0,j3,q3,q0,q5,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,q2,q7,j0,j3,q5,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ez,q2,q7,j0,j3,q5,f1,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q2,q7,j0,j3,q3,q5,f1,f4,f7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ez,q2,q7,j0,j3,q5,f1,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,ez,q2,q7,j0,j3,q3,q5,f1,f4,f7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ez,q2,q7,j0,j3,q5,f1,f4,f7]
      ·rcases h.fix with j4|⟨j4,f1,f4⟩
       ·linarith only[q8,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,q2,q7,j0,j3,q3,q0,q5,j2,f4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
     rcases h.neg hz with q0|⟨q0,q4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,q2,q7,j0,j3,q3,f0,g2,ve,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,q2,q7,j0,j3,q3,g2,ve,q4]
   ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
     ·rcases h.uCases with q5|⟨q5,q8,j2,j6,g0⟩
      ·rcases h.zeros60 with ⟨j4,f1⟩|⟨j4,f1⟩|⟨j4,f1,f4,f7⟩|⟨j4,f1,f4,f7⟩|⟨j4,f1,f4,f7⟩|⟨j4,f1,f4,f7⟩|⟨j4,f1,f4,f7⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,q7,q1,j0,j3,q3,q0,q5,j4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·rcases step53 w (0) with j7|j7
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.pay.pos,h.pay.pole.1,q7,q1,j0,j3,q3,q0,q5,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ay,q7,q1,j0,j3,q0,q5,f1,q9,j7]
        ·rcases step53 w (0) with j7|j7
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.pay.pos,h.pay.pole.1,q7,q1,j0,j3,q3,q0,q5,j7]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ez,q2,q7,j0,j3,q5,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ez,q2,q7,j0,j3,q5,f1,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,q2,q7,j0,j3,q3,q5,f1,f4,f7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ez,q2,q7,j0,j3,q5,f1,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,ez,q2,q7,j0,j3,q3,q5,f1,f4,f7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ez,q2,q7,j0,j3,q5,f1,f4,f7]
      ·rcases h.fix with j4|⟨j4,f1,f4⟩
       ·linarith only[q8,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,uk,q2,q7,j0,j3,q3,q0,q5,j2,f4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
     rcases h.neg hz with q0|⟨q0,q4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,h.pay.pole.1,q2,q7,j0,j3,q3,f0,g2,ve,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,h.pay.pole.1,kz,q2,q7,j0,j3,q3,g2,ve,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q7,q1,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f5⟩|⟨q2,q7,f5⟩|⟨q2,q7⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,av,cm,hg,ie,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,q7,q1,q3,j5]
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
   ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,ie,q2,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,ie,q2,q7,q1,j5]
    ·linarith only[q2,q3]
    ·linarith only[q2,q3]
  ·rcases hf with q1|q1
   ·rcases h.far1 hg more q2 with q3|q3
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,q2,q7,q1,q3,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q2,q7,q1,q3,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q2,q7,q1,q0,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q2,q7,q1,q0,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
   ·rcases h.far1 hg more q2 with q3|q3
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q7,q1,q3,j1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q2,q7,q1,q3,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q2,q7,q1,q0,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
     ·rcases costs53 mix hp with ⟨q5,q8⟩|⟨q5,q8,j2⟩|⟨q5,q8,j2⟩|⟨q5,q8⟩
      ·linarith only[q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q2,q7,q1,q0,q4,j2]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
  ·rcases id hp with q1|⟨q1,j0⟩|q1
   ·linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩
    ·linarith only[q2,q3]
    ·linarith only[q2,q6]
    ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,q2,f5,j0,j5]
    ·linarith only[q1,q3]
   ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·linarith only[q1,q6]
    ·linarith only[q1,q3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,f5,q1,q6]
  ·rcases costs53 mix hp with ⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩
   ·linarith only[q2,q1]
   ·linarith only[q2,j0]
   ·linarith only[q2,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q2,f5,j0]
  ·rcases costs53 mix hp with ⟨q1,j0⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩
   ·linarith only[q2,q1]
   ·linarith only[q2,j0]
   ·linarith only[q2,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q2,q7,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pole.1;have y9:=h.pay.pos;have o0:=h.q.he.1;have o2:=h.q.hv.1;have o3:=h.q.hv.2;have o4:=h.q.hc;have o6:=h.q.hi;have o8:=h.q.ha;have t1:=h.cz;have t3:=h.b0;have t4:=h.so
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
   ·rcases nu2 with q1|q1
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,hL,hX,wax1,q1,q0,q4]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,q3,q4,j1,j9]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,q3,q4,j1,j9]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,q3,q0,q4,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q3,q4]
      ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax0,wax1,q3,q4,j1,j9]
      ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax0,wax1,q3,q4,j1,j9]
      ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,q3,q0,q4,j1]
    ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,hL,hX,wax1,q1,q5,q8]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,q0,q8,j2,j6]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hs,wax0,wax1,q0,q8,j2,j6]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hs,wax0,wax1,q0,q5,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,hL,hX,wax1,q1,q5,q8]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,q0,q8,j2,j6]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,q0,q8,j2,j6]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,q0,q5,q8,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,q3,q0,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,q3,q0,q8,j2]
   ·rcases nu2 with q1|q1
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax1,wax2,wax3,q1,q0,q4]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax1,wax2,wax3,q1,q0,j9]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,wax3,q3,j1,j9]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax3,q3,q0,q4,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax1,wax2,wax3,q1,q0,q4]
      ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3,j9]
      ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax0,wax1,wax3,q3,j1,j9]
      ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax3,q3,q0,q4,j1]
    ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q5,j6]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hs,wax0,wax1,wax3,q0,j2,j6]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hs,wax0,wax3,q0,q5,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q5,j6]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0,j2,j6]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax3,q0,q5,q8,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax3,q3,q0,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax3,q3,q0,q8,j2]
   ·rcases nu2 with q1|q1
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax1,wax2,wax3,q1,q0,q4]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax1,wax2,wax3,q1,q0,j9]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax1,wax2,wax3,q1,q0,j9]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax3,q3,q0,q4,j1]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hs,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hs,wax1,wax2,wax3,q1,q5,j6]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hs,g0x0,wax1,wax2,wax3,q1,q0,j6]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hs,g0x0,wax3,q1,q0,q5,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax0,wax3,q3,q0,q8,j2]
    ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o6,t3,t4,t1,y9,y5,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q5,j6]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hs,wax0,wax1,wax2,wax3,q0,j6]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hs,wax0,wax3,q0,q5,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q5,q8]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q5,j6]
       ·rcases splitGap53 h.q.hp (by decide) (31) with j4|j4
        ·linarith only[o4,h.q.he.2,o3,t3,t4,t1,y9,um,ut,hk,g0x0,wax1,wax2,wax3,q1,q3,j6,j4]
        ·rcases step53 w (42) with q9|q9
         ·rcases h.fix with j7|⟨j7,f8,g8⟩
          ·linarith only[o4,o0,o6,t1,y9,ut,ie,hk,g0x0,wax1,wax2,wax3,j6,j4,q9,j7]
          ·linarith only[o4,o0,o6,t1,y9,um,av,hk,g0x0,wax1,wax2,wax3,j6,j4,q9,f8,g8]
         ·rcases step53 k (21) with j7|j7
          ·linarith only[o4,o2,t3,t4,t1,y9,um,ut,ie,hk,g0x0,wax1,wax2,wax3,j6,j4,j7]
          ·linarith only[o4,o6,t3,t4,t1,y9,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,j6,q9,j7]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,ie,hk,g0x0,wax3,q1,q3,q5,q8,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax3,q3,q0,q8,j2]
      ·rcases eqn2 with ⟨q5,q8⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2,j6⟩|⟨q5,q8,j2⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax3,q3,q0,q8,j2]
   ·rcases nu2 with q1|q1
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,wax2,q1,q0,q4]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o0,o6,o8,h.q.hs,t3,t4,t1,y9,y5,av,hg,hk,rv,lmu2,xmu2,wax2,q1,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,wax2,q1,q0,q4]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o0,o6,o2,o8,t3,t4,t1,y9,y5,av,hg,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o0,o6,o8,h.q.hs,t3,t4,t1,y9,y5,av,hg,hk,rv,lmu2,xmu2,wax2,q1,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q0,q4]
      ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o0,o6,o8,h.q.hs,t3,t4,t1,y9,y5,av,hg,hk,rv,lmu,xmu,wax2,q3,j1]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩
      ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q0,q4]
      ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o6,o3,t3,t4,t1,y9,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q0,j9]
      ·linarith only[o4,o0,o6,h.q.hr,h.q.hs,t1,y9,y5,ut,uk,rv,g0x0,wax0,wax1,wax2,j1]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q3|q3
    ·linarith only[o0,o6,o2,o8,t3,t4,t1,y9,y5,av,cm,hk,hX,lmu2,xmu2,g0x0,y2,y,q1,q3]
    ·linarith only[o0,o6,o8,t3,t4,t1,y9,y5,un,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,q1,q3]
   ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[o0,o6,o8,t3,t4,t1,y9,y5,un,av,cm,hs,xmu2,lmu,xmu,g0x0,y2,y,q1,q0]
     ·linarith only[o6,t3,t4,t1,y9,y5,ut,uv,cm,ie,hk,lmu2,xmu2,g0x0,y2,y,q1,q3,q0]
    ·rcases nu with q0|q0
     ·linarith only[o0,o6,o8,t3,t4,t1,y9,un,ut,av,cm,hs,rv,lmu,xmu,g0x0,y2,y,q6,q0]
     ·rcases h.bucket hg with q5|⟨q5,q8⟩|⟨q5,q8⟩|⟨q5,q8⟩
      ·linarith only[g0x0,q5]
      ·linarith only[o0,o6,h.q.hr,h.q.hs,t1,y9,y5,ut,uk,rv,xmu2,g0x0,y2,y,q3,q6,q0,q8]
      ·linarith only[o0,o6,h.q.hr,h.q.hs,t1,y9,y5,ut,uk,rv,xmu2,y2,y,q3,q6,q0,q5,q8]
      ·linarith only[o0,o6,h.q.hK,t3,t4,t1,y9,ut,ur,cm,hk,rv,xmu,y2,y,q3,q6,q0,q8]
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
   ·rcases extra with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3,_⟩|⟨q1,j0⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3,_⟩|⟨q1,j0⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (57) with q3|q3
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,j0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,j0,q3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3,_⟩|⟨q1,j0⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,j8]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3⟩|⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3⟩|⟨q1,j0,j3,_⟩|⟨q1,j0⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases step53 r (89) with q3|q3
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,j3,q3]
     ·rcases h.vCases with q0|⟨q0,q4,j1,j9,f3,g4⟩
      ·rcases h.uCases with q5|⟨q5,q8,j2,j6,g0⟩
       ·rcases step53 a (0) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,j3,q3,q0,q5,j4]
        ·rcases step53 k (83) with q9|q9
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,j3,q3,q5,q9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,j3,q0,q5,j4,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,j3,q0,q8,j2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,j3,q0,q4,g4]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·linarith only[q1,q3]
     ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q6,j1]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
      ·rcases step53 p (373) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j0,j8,q0,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,hg,lm,high.w2,wax0,wax1,wax2,q1,j5,q0,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q1,j0,j3,j8,j5,q0]
     ·linarith only[wax0,q3]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
     ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j0,j8,q3,j1]
      ·linarith only[wax0,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,q6]
    ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j0,j8,j5]
     ·linarith only[wax0,q3]
    ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j0,j8,j5]
     ·linarith only[wax0,q3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
     ·rcases h.cash67 with q3|⟨q3,q6⟩
      ·linarith only[q1,q3]
      ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q6,q4]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q1,j0,j8,q6]
     ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
      ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,y7,q1,j0,j8,q3,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,q6]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,j0,j8,q6]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,j0,j8,q6]
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8⟩|⟨q1,j0,j3,j8,f6⟩|⟨q1,j0,j3,j8,f6⟩
     ·rcases h.cash67 with q3|⟨q3,q6⟩
      ·linarith only[q1,q3]
      ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,q6,q4]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q1,j0,j8,q6]
     ·rcases h.vCases with q3|⟨q3,q6,j5,f0,g1,g2⟩
      ·rcases extra with ⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1⟩|⟨q0,q4⟩|⟨q0,q4,j1,j9⟩|⟨q0,q4,j1⟩|⟨q0,q4,j1,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax1,ge8,q1,j0,j8,q3,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,q6]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,j0,j8,q6]
     ·rcases extra with ⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5⟩|⟨q3,q6⟩|⟨q3,q6,j5,f0⟩|⟨q3,q6,j5⟩|⟨q3,q6,j5,_⟩|⟨q3,q6⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,j0,j8,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
