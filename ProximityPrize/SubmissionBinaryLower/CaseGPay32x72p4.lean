import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false

section

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x32x160r0:MixRules62 .psi 32 ⟨40000003000,28980354650,-39999997000,12708981370,19810349184,-32519330154,-7298116980,0,49389897,120,289459795,370338461,-10822990459,10,1160958962,0,29907432⟩ 984997987:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f5,g2⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases mix with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ue,ezr,erz,q3,q5,g2,j6]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,re,ue,ezr,erz,q3,q5,g2,j6,f4]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
    ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩
     ·rcases h.cash67 with q4|⟨q4,j7⟩
      ·linarith only[q1,q4]
      ·rcases splitGap53 h.modT (by decide) (17) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ezr,erz,q3,q5,q8,q0,j7,q7]
       ·rcases step53 w (0) with q6|q6
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,un,ez,ezr,q3,q5,q8,q0,j7,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ezr,erz,az,q3,q5,q8,q0,q7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,ez,q3,q5,q8,q0,q1,j0]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[j0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q0,q1,j2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q3,q5,q8,q1,q4,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j5,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q3,q5,q8,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q3,q5,q8,q1,q4]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[j0,q4]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q0,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q5,q8,q0,q1,j2,q4,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ez,erz,q3,q5,q8,q0,q1,j5,j2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j5,j2]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[j0,q4]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q5,q8,q1,q4,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ez,erz,q3,q5,q8,q0,q1,j5,j2,q4]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[j0,q4]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q8,q0,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ez,erz,q3,q5,q8,q0,q1,j5,j2,q4]
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·rcases splitGap53 h.modT (by decide) (17) with q4|q4
      ·rcases step53 w (0) with q7|q7
       ·rcases step53 T (65) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (16) with j8|j8
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,un,ue,erz,q3,q5,q8,j0,q7,j8]
         ·linarith only[un,q6,j8]
        ·rcases splitGap53 h.modT (by decide) (16) with j8|j8
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,av,ezr,q3,q5,q8,j0,q7,q6,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,re,ue,ezr,erz,q3,q5,q8,q7,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q3,q5,q8,j0,q4,q7]
      ·rcases step53 w (0) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.floor,re,av,ue,ezr,erz,q3,q5,q8,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,ezr,erz,az,q3,q5,q8,q4,q7]
    ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩
     ·rcases h.cash67 with q4|⟨q4,j7⟩
      ·linarith only[q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,q3,q5,q8,q0,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,q8,q0,j0]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[j0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q3,q5,q8,q1,q4,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j5,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q4]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[j0,q4]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q5,q8,q1,q4,q7,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,j5,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,q4,f0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j5,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q7,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j5,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q1,q6]
        ·linarith only[j0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j2,q4,q7,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q5,q8,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,j5,j2,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q4,q6]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q3,q5,q8,q1,q4,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j5,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j5,q4,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j5,j2]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[j0,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q3,q5,q8,q1,j7,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q5,q8,q1,j2,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q3,q5,q8,q1,q7]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[j0,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q3,q5,q8,q1,j7,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q5,q8,q1,j2,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q8,q1,j2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q8,q1,j2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q5,q8,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q3,q5,q8,q1,q7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,re,yn,ya,ezr,erz,q3,q5,q8,j3]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q0|⟨q0,q9,j4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,rb,ez,erz,q3,q5,q8,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,q3,q5,q8,j4]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q8,j3⟩
   ·rcases mix with ⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1,f7⟩|⟨q0,q9⟩|⟨q0,q9,j4⟩|⟨q0,q9⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4⟩|⟨q0,q9⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,rb,ez,erz,q3,q5,q2,q9]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2,f9⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q5,q9,j0]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases mix with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,kz,kwz,q3,q5,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,uk,ez,kz,kwz,q3,q5,q8,j3]
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,q5,q2,q8,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f5⟩|⟨q3,q5,f5⟩|⟨q3,q5⟩
  ·rcases costs53 mix hp with ⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q5,q8,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,q8,q0]
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q5,j3,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,j3,q0]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q9⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4⟩|⟨q0,q9⟩
    ·linarith only[q3,q0]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q5,j4,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,j4,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f3⟩|⟨q4,j7,f3⟩|⟨q4,j7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,q3,q5,q2,q0,j0,f3]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f3⟩|⟨q4,j7,f3⟩|⟨q4,j7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,q3,q5,q0,q1,j0,f3]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f3⟩|⟨q4,j7,f3⟩|⟨q4,j7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q5,q0,q1,j0,f3]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f3⟩|⟨q4,j7,f3⟩|⟨q4,j7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q2,q0,j0,f3]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f3⟩|⟨q4,j7,f3⟩|⟨q4,j7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q0,q1,j0,f3]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f3⟩|⟨q4,j7,f3⟩|⟨q4,j7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q0,q1,j0,f3]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
  ·rcases costs53 mix hp with ⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q8]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,gr,her,f5,q2,q8,j3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,f5,q2,q8]
  ·rcases costs53 mix hp with ⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q8]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q3,f5,q8]
  ·rcases costs53 mix hp with ⟨q2,q8⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q8]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q3,q5,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hi;have t3:=h.q.ha;have t6:=h.cz;have t7:=h.bi;have t9:=h.so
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
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,hL,wax1,q2,q1,j0]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,q0,j0,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,q0,j0,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,q0,q1,j5]
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,hL,wax0,wax1,q0,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,q0,j0,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,q0,j0,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,q0,q1,j5]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,hL,wax1,q2,q1,j0]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,q0,j0,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,q0,j0,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,q0,q1,j5]
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,hL,wax1,q2,q1,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,q0,j0,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,q0,j0,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j0]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,wax3,q0,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax3,q0,q1,j5]
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax3,q0,q1,j5]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax1,wax3,q2,q1,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax1,wax3,q2,q1,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,wax3,q0,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax3,q0,q1,j5]
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax1,wax3,q2,q1,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax1,wax3,q2,q1,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax3,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j0]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax3,q0,q1,j5]
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j0]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax1,wax3,q2,q1,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,ut,uv,av,hg,ie,hk,lmu2,wax0,wax3,q2,q0,q1,j5]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax1,wax3,q2,q1,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax1,wax3,q2,q1,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,wax3,q0,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax3,q0,q1,j5]
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax1,wax3,q2,q1,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax1,wax3,q2,q1,j2]
      ·rcases h.cash67 with q4|⟨q4,j7⟩
       ·rcases splitGap53 h.q.hp (by decide) (7) with q7|q7
        ·linarith only[o9,o6,o8,t7,t9,t6,o4,ut,hg,hk,wax1,wax3,q2,q1,j2,q4,q7]
        ·linarith only[o9,o6,t1,t7,t9,t6,o4,o1,un,uv,hs,g0x0,wax1,wax3,j2,q7]
       ·rcases step53 T (2) with q7|q7
        ·rcases step53 w (10) with q6|q6
         ·linarith only[o9,o6,t7,t9,t6,uv,av,hg,ie,hk,wax1,wax3,q2,q1,j2,j7,q7,q6]
         ·linarith only[o9,o6,o7,t9,t6,o4,um,hg,ie,hk,wax1,wax3,q2,q1,j2,q4,q6]
        ·rcases step53 w (10) with q6|q6
         ·rcases h.vCases with j8|⟨j8,g8,y3,y4,g9,y5⟩
          ·linarith only[o9,o6,o8,t7,t6,o4,um,av,hg,hk,wax1,wax3,q2,q1,j2,j7,q6,j8]
          ·have vr:=hv j8
           linarith only[q7,g9]
         ·linarith only[o9,o6,o7,t9,t6,o4,um,ie,hk,hs,g0x0,wax1,wax3,j2,q7,q6]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax3,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax2,q2,q1,j0]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax2,q2,q1,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax2,q2,q1,j2]
      ·linarith only[o9,o6,t1,t7,t9,t6,o4,o1,un,av,ue,hs,rv,lmu2,g0x0,wax2,q2,j5]
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax2,q2,q1,j0]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax2,q2,q1,j2]
      ·linarith only[o9,o6,t1,o7,t3,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax2,q2,q1,j2]
      ·linarith only[o9,o6,t1,t7,t9,t6,o4,o1,un,av,ue,hs,rv,lmu2,g0x0,wax2,q2,j5]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax2,q2,q1,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax2,q2,q1,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,ut,uv,av,hg,ie,hk,lmu,wax0,wax2,q2,q0,q1,j2]
      ·linarith only[o9,o6,t1,t7,t9,t6,o4,o1,un,av,ue,hs,rv,lmu,g0x0,wax2,q0,j5]
     ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax2,q2,q1,j0]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax2,q2,q1,j2]
      ·linarith only[o9,o6,t7,t9,t6,o4,um,ut,uv,hg,ie,hk,wax0,wax2,q2,q1,j2]
      ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
       ·rcases step53 w (0) with q7|q7
        ·linarith only[o9,t7,t6,o4,o1,h.oddLimit,re,un,ue,yn,hk,g0x0,wax0,wax2,j5,q4,q7]
        ·rcases h.uCases with q6|⟨q6,f2,g6,y6,y8⟩
         ·rcases step53 i (0) with j8|j8
          ·rcases nearDiv53 nuq2 with j9|⟨j9,o0⟩
           ·linarith only[o9,o6,t7,t9,t6,o4,o1,hs,g0x0,wax0,wax2,q2,j5,q4,q6,j8,j9]
           ·rcases step53 k (0) with f1|f1
            ·linarith only[o7,h.b0,t9,q7,j8,f1]
            ·linarith only[o9,o6,t1,t7,t6,o4,o1,hk,g0x0,wax0,wax2,j5,q4,q7,q6,f1]
          ·linarith only[o9,o6,t7,t9,t6,o4,o1,re,hk,g0x0,wax0,wax2,j5,q4,q6,j8]
         ·rcases h.cash67 with j8|⟨j8,g8⟩
          ·linarith only[f2,j8]
          ·rcases step53 T (7) with j9|j9
           ·rcases splitGap53 h.modT (by decide) (1) with f1|f1
            ·linarith only[o9,o6,o8,t7,t6,uk,ue,hk,g0x0,wax0,wax2,j5,q4,q6,g6,g8,f1]
            ·linarith only[q6,j9,f1]
           ·rcases splitGap53 h.modT (by decide) (1) with f1|f1
            ·linarith only[um,j9,f1]
            ·linarith only[o9,o6,o8,t7,t6,o4,uk,ue,hk,g0x0,wax0,wax2,j5,q4,q6,f1]
       ·have vr:=hv q4
        rcases nearDiv53 nuq2 with q7|⟨q7,f0⟩
        ·linarith only[o9,o6,o8,t7,t9,t6,o4,o1,hs,g0x0,wax0,wax2,q2,j5,q4,g1,q7]
        ·rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
         ·linarith only[o6,vr,q6]
         ·linarith only[o9,o6,t1,t7,t9,t6,o4,o1,hs,g0x0,wax0,wax2,j5,q4,g1,q6]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[o6,t1,o7,t3,t7,t9,t6,o4,o1,av,cm,hs,hL,lmu2,g0x0,y2,y,q2,q0]
    ·linarith only[o6,t1,o7,t3,t7,t9,t6,o4,o1,av,cm,hs,lmu2,lmu,g0x0,y2,y,q2,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,t1,t7,t9,t6,o4,o1,un,av,ue,cm,hs,rv,lmu,g0x0,y2,y,q2,q0]
    ·linarith only[o6,t7,t9,t6,o4,ut,uv,ue,cm,hk,hs,rv,lmu2,g0x0,y2,y,q2,q0]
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
   ·rcases extra with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3,_⟩|⟨q2,q8⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3,_⟩|⟨q2,q8⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·rcases step53 i (0) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q8,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q8,q0,q1,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,q8,q9,j4]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3,_⟩|⟨q2,q8⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax3,j6]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3,_⟩|⟨q2,q8⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax2,j3,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,j3,q9,j4]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3,_⟩|⟨q2,q8⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.vCases with q0|⟨q0,q9,j4,j1,f7,g7⟩
     ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5,j2,f9⟩|⟨q1,j0,j5,j2,f9⟩
      ·rcases h.cash67 with q4|⟨q4,j7⟩
       ·linarith only[q1,q4]
       ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,j7]
      ·rcases step53 p (53) with q4|q4
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q1,j0,j2,q4]
       ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,q0,q1,j5,q4]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q1,j0,j2]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q1,j0,j2]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q1,j0,j2]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,q0,q9,g7]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3⟩|⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3⟩|⟨q2,q8,j3,_⟩|⟨q2,q8⟩
     ·linarith only[wax0,q2]
     ·linarith only[wax0,q2]
     ·linarith only[wax0,q2]
     ·linarith only[wax0,q2]
     ·linarith only[wax0,q2]
     ·linarith only[wax0,q2]
     ·linarith only[wax0,q2]
     ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1,f7⟩|⟨q0,q9,j4,j1,f7⟩
      ·rcases h.cash67 with q1|⟨q1,j0⟩
       ·linarith only[q0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q8,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q8,q0,j4,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q8,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,q0,q9,j4,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,q0,q9,j4,j1]
    ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
     ·rcases h.cash67 with q0|⟨q0,q9⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j2⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q9,j0]
     ·rcases extra with ⟨q0,q9,j4,j1⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4,_⟩|⟨q0,q9⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q2,j3,j6,q9]
     ·rcases extra with ⟨q0,q9,j4,j1⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4,_⟩|⟨q0,q9⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q2,j6,q9]
     ·rcases extra with ⟨q0,q9,j4,j1⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4,_⟩|⟨q0,q9⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q8,j3,j6,q9]
     ·rcases extra with ⟨q0,q9,j4,j1⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4⟩|⟨q0,q9,j4,_⟩|⟨q0,q9⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q8,j3,j6,q9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q2|⟨q2,q8,j3,j6,f4,y0⟩
   ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
    ·rcases hb2 g0x0 with q1|⟨q1,j0⟩|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,g0x1,y,y2,q0,q1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,g0x1,y,y2,q0,q1,j0]
     ·rcases h.mains60 high with ⟨q4,j7⟩|⟨q4,j7,f3,f6⟩|⟨q4,j7,f3,f6⟩|⟨q4,j7,f3,f6,f8⟩|⟨q4,j7,f3,f6,f8⟩
      ·rcases h.cash67 with q7|⟨q7,f0⟩
       ·linarith only[q4,q7]
       ·rcases step53 k (45) with q6|q6
        ·rcases step53 r (42) with j8|j8
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,g0x0,j8]
         ·rcases step53 T (23) with j9|j9
          ·rcases step53 b (0) with f1|f1
           ·linarith only[h.q.hL,h.q.he.2,h.cz,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,f0,q6,j8,j9,f1]
           ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,f0,j8,f1]
          ·rcases step53 b (0) with f1|f1
           ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pos,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,q6,j8,j9,f1]
           ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,j8,j9,f1]
        ·rcases step53 T (28) with j8|j8
         ·rcases step53 p (1) with j9|j9
          ·rcases step53 w (85) with f1|f1
           ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,un,high.eq,g0x0,g0x1,y,y2,q2,q1,f0,j8,j9,f1]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,f0,q6,f1]
          ·rcases step53 r (42) with f1|f1
           ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,g0x0,f1]
           ·rcases step53 T (27) with g3|g3
            ·rcases step53 w (85) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,g0x1,y,y2,q2,q0,f0,q6,f1,g3,d10x0]
             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,f0,q6,j9,d10x0]
            ·rcases step53 w (85) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,g0x1,y,y2,q2,q0,f0,q6,j8,f1,d10x0]
             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q6,j9,g3,d10x0]
         ·rcases splitGap53 h.modT (by decide) (7) with j9|j9
          ·linarith only[q0,j8,j9]
          ·rcases step53 r (42) with f1|f1
           ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,g0x0,f1]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q6,j9,f1]
      ·rcases splitGap53 h.q.hp (by decide) (20) with q7|q7
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q7]
       ·rcases step53 a (0) with q6|q6
        ·rcases step53 k (45) with j8|j8
         ·rcases step53 r (42) with j9|j9
          ·linarith only[h.q.ha,high.eq,g0x0,j7,q7,j9]
          ·linarith only[high.eq,g0x0,q1,q6,j8,j9]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q0,f3,f6,j8]
        ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,j7,f3,q6]
      ·rcases step53 b (0) with q7|q7
       ·rcases step53 k (45) with q6|q6
        ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q1,j7,q6]
        ·rcases step53 p (32) with j8|j8
         ·rcases step53 w (85) with j9|j9
          ·linarith only[h.q.he.2,high.eq,g0x0,q2,q1,f3,f6,q6,j8,j9]
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,f6,q7,q6,j9]
         ·rcases step53 r (42) with j9|j9
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,j7,j9]
          ·rcases step53 w (85) with f1|f1
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q0,f6,q7,q6,j9,f1]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q7,q6,j8,f1]
       ·linarith only[h.q.he.2,h.bi,q2,j7,q7]
      ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,j7,f6]
      ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,j7,f6]
    ·rcases hb2 g0x0 with q1|⟨q1,j0⟩|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,high.eq,g0x0,g0x1,y,y2,q9,j4,q1]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,high.eq,g0x0,g0x1,y,y2,q9,j4,q1,j0]
     ·rcases h.fix with q4|⟨q4,j7,f3⟩
      ·linarith only[q9,q4]
      ·rcases h.cash67 with q7|⟨q7,f0⟩
       ·linarith only[q9,q7]
       ·rcases splitGap53 h.modT (by decide) (5) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (21) with j8|j8
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,j4,j8]
         ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,high.w5,g0x0,g0x1,y,y2,q2,q1,f0,q6,j8]
        ·rcases splitGap53 h.q.hp (by decide) (21) with j8|j8
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,j4,j8]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.w5,g0x0,g0x1,y,y2,q2,q1,q6,j8]
   ·rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q8,y0,q0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q8,y0,q0,q9]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q8,y0,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q2|⟨q2,q8,j3⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y,y2,q2,q8]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end


section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x32x64r3:Rules53 .g 32 ⟨10000003000,9790651988,-9398112841,2258771929,5417432239,7676203768,-1636806762,0,486840934,120,139567346,200628253,-3086233367,10,381437151,0,173387218⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f5,g2⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,q3,q5,g2]
  ·rcases h.noGPay with q2|⟨q2,q8⟩|q2
   ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pos,av,ezr,erz,hz.hw,q3,q5,q2,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,q3,q5,q2,q0,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q5,q2,q0,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q5,q2,q0,j4,j1]
    ·rcases h.vCases with q1|⟨q1,j0,j5,j2,f9,g0⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[h.q.he.1,h.q.hv.2,q3,q2,j4,q1,vr,vw]
    ·rcases h.vCases with q1|⟨q1,j0,j5,j2,f9,g0⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[h.q.he.1,h.q.hv.2,q3,q2,j4,q1,vr,vw]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ur,erz,az,hz.hw,q3,q5,q9]
   ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,av,ur,erz,az,hz.hw,q3,q5,q2,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,q3,q5,q2,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,j1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,az,hz.hw,q3,q5,q0,j4,j1]
    ·rcases h.vCases with q1|⟨q1,j0,j5,j2,f9,g0⟩
     ·rcases h.neg hz with q4|⟨q4,j7⟩
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.oddLimit,ut,ay,erz,q3,q5,q0,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,q3,q5,q2,q0,j1,q1,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q5,q2,j1,q1,j0,g0,vr]
    ·rcases h.vCases with q1|⟨q1,j0,j5,j2,f9,g0⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q5,j1,q1,j0,g0,vr,vw]
  ·rcases h.fix with q2|⟨q2,q8,j3⟩
   ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q3,q5,q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,ut,erz,q3,q5,q2,q0]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,ezr,erz,q3,q5,q9]
  ·rcases h.fix with q2|⟨q2,q8,j3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,rb,erz,q3,q5,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q5,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f5⟩|⟨q3,q5,f5⟩|⟨q3,q5⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,uk,cm,hg,ie,q5,q2]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q3,q5,q2]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,q3,q5,q0]
    ·rcases splitGap53 h.q.hp (by decide) (17) with q1|q1
     ·linarith only[h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q3,q5,q0,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,q3,q5,q0,q1]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,ie,gr,q3,q5,q2]
  ·rcases id hp with q2|⟨q2,q8⟩|q2
   ·linarith only[q3,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,q3,f5,q8]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,f5,q2]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,q3,f5]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o7:=h.q.hv.1;have o9:=h.q.hc;have t1:=h.q.hi;have t6:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,h.b0,h.so,t6,o4,o1,av,hg,hs,hL,wax0,wax1,q2]
    ·linarith only[o9,o5,t1,h.b0,h.so,t6,o4,um,ut,hg,ie,hs,hL,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,h.b0,h.so,t6,o4,o1,av,hg,hs,wax0,wax1,wax3,q2]
    ·linarith only[o9,o5,t1,h.b0,h.so,t6,o4,um,ut,hg,ie,hs,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,h.b0,h.so,t6,o4,o1,av,hg,hs,wax0,wax1,wax3,q2]
    ·linarith only[o9,o5,t1,h.b0,h.so,t6,o4,um,ut,hg,ie,hs,wax0,wax1,wax3,q2]
   ·linarith only[o9,o5,t1,h.q.hr,h.q.hs,h.bi,t6,o4,o1,ue,ie,hs,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o5,t1,o7,h.q.ha,h.b0,h.so,t6,o4,o1,av,cm,hs,hL,lmu,g0x0,y,q2]
   ·linarith only[o5,t1,h.bi,t6,o4,o1,uk,cm,ie,hk,hs,rv,lmu,g0x0,y,q2]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q2|q2
    ·rcases step53 r (28) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,q2,q0]
    ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,q2,q0]
     ·rcases step53 r (30) with q1|q1
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q2,j4,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax1,q0,q9,q1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (22) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q2,q0]
    ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
      ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax2,q2,q0,q1,q4]
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q1,j7,f6]
      ·rcases step53 w (42) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,q0,q1,q4]
       ·rcases step53 k (21) with q7|q7
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,q0,q1,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,q0,q4,q7]
     ·rcases step53 k (21) with q1|q1
      ·rcases step53 e (0) with q4|q4
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,j4,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,q9,j4,q1,q4]
      ·rcases h.fix with q4|⟨q4,j7,f3⟩
       ·linarith only[q9,q4]
       ·rcases h.cash67 with q7|⟨q7,f0⟩
        ·linarith only[q9,q7]
        ·rcases step53 r (24) with q6|q6
         ·linarith only[hg,high.eq,wax0,j4,q1,q6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax2,q1,j7,f0,q6]
   ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q9⟩
     ·linarith only[q2,q0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,av,hg,high.eq,high.w2,wax0,wax1,wax2,q9,q1]
      ·rcases h.uCases with q4|⟨q4,j7,f3,f6,f8⟩
       ·rcases splitGap53 h.modT (by decide) (10) with q7|q7
        ·rcases step53 p (18) with q6|q6
         ·rcases step53 a (1) with j8|j8
          ·linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,q9,q1,q7,q6,j8]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j9|j9
           ·linarith only[ay,j8,j9]
           ·rcases step53 k (26) with f1|f1
            ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q9,q7,q6,f1]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,q9,q4,q7,q6,f1]
         ·rcases step53 k (26) with j8|j8
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q1,q4,q7,j8]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,q9,q1,q4,q7,j8]
        ·rcases step53 k (26) with q6|q6
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q1,q4,q6]
         ·rcases step53 T (46) with j8|j8
          ·rcases splitGap53 h.modT (by decide) (11) with j9|j9
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,q9,q1,q4,q6,j9]
           ·linarith only[un,j8,j9]
          ·rcases splitGap53 h.modT (by decide) (11) with j9|j9
           ·linarith only[q4,j8,j9]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q1,q4,q6,j9]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
        ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,uv,hg,ie,lm,high.eq,wax0,wax1,wax2,q9,q4,f3,q7]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q4,q7]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q8,j6,q0]
     ·rcases step53 p (79) with q1|q1
      ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
       ·linarith only[h.q.hc,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6,q0,q1,q4]
       ·linarith only[h.q.hv.2,ie,high.eq,g0x0,wax0,j6,q0,q1,q4,j7]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q8,q0,q1]
    ·rcases h.vCases with q0|⟨q0,q9,j4,j1,f7,g7⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q9]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
     ·rcases h.cash67 with q0|⟨q0,q9⟩
      ·linarith only[q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q8,j6]
    ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
     ·rcases h.cash67 with q0|⟨q0,q9⟩
      ·linarith only[q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q8,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,q8⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,q2,q8]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1,f7⟩|⟨q0,q9,j4,j1,f7⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2,j0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q9,j1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q9,j1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q9,j1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q9,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,q8,j3⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.w2,g0x0,g0x1,y,q2,q8]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,la,high.eq,high.w2,g0x1,y]

theorem payCase72x32x71r1:Rules53 .g 32 ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f5,g2⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q5,g2]
  ·rcases h.noGPay with q2|⟨q2,q8⟩|q2
   ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,un,ezr,erz,az,hz.hw,q3,q5,q2,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,ez,q3,q5,q2,q0,q9]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q2,q0,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q2,q0,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q2,q0,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q2,q0,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q3,q5,q2,q0,j4,j1,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q5,q0,j4,j1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q0,q6]
        ·linarith only[q9,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q4,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q0,q6]
        ·linarith only[q9,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q0,q6]
        ·linarith only[q9,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q0,q6]
        ·linarith only[q9,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[h.q.he.1,h.q.hv.2,q3,q2,j4,q4,vr,vw]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q3,q5,q2,q0,j4,j1,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q0,q6]
        ·linarith only[q9,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q4,q6,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q0,q6]
        ·linarith only[q9,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q7]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q0,q6]
        ·linarith only[q9,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
        ·linarith only[q0,q6]
        ·linarith only[q9,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q1,q4,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[h.q.he.1,h.q.hv.2,q3,q2,j4,q4,vr,vw]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q3,q5,q2,q0,j4,j1,q1]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,un,ezr,erz,az,hz.hw,q3,q5,q9]
   ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,q3,q5,q2,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,q2,q9]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q5,q0,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q5,q0,q1,q7,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j4,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,q1,j7,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j4,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j4,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j4,j1,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q7]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q5,q1,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q5,j1,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q0,j4,q1,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q5,q0,j4,j1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q3,q5,q0,j0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q5,q0,j1,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q0,j1,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q0,j1,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q3,q5,q0,j0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q0,j1,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q5,q0,j1,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
  ·rcases h.fix with q2|⟨q2,q8,j3⟩
   ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q3,q5,q2,q0]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,ut,ezr,erz,q3,q5,q2,q0]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q3,q5,q9]
  ·rcases h.fix with q2|⟨q2,q8,j3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,rb,ez,erz,q3,q5,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q3,q5,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f5⟩|⟨q3,q5,f5⟩|⟨q3,q5⟩
  ·rcases hf with q2|q2
   ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uk,cm,hg,ie,lf,q5,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q4|q4
      ·rcases h.vCases with q7|⟨q7,f0,g4,y1,g5,y9⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,uk,ie,lf,q5,q0,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,un,uk,ie,lf,q5,q0,q1,q4,q7,g5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,ie,q5,q0,q1,q4]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,ie,lf,q5,q2,q1,j0]
     ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,uk,ie,lf,q5,q2,q1,j0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,uk,ie,lf,q5,q2,q1,j0]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,q2]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,q3,q5,q0]
    ·rcases splitGap53 h.q.hp (by decide) (17) with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,q0,q1]
     ·rcases h.bucket hg with q4|⟨q4,j7⟩|⟨q4,j7⟩|⟨q4,j7⟩
      ·rcases h.uCases with q7|⟨q7,f0,g4,y1,g5⟩
       ·rcases step53 k (14) with q6|q6
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,q3,q5,q1,q4,q7,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,q3,q5,q1,q4,q7,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,q3,q5,q0,f0,g4]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q0,q4,j7]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q0,q4,j7]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q0,q4,j7]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,ie,gr,q3,q5,q2]
  ·rcases id hp with q2|⟨q2,q8⟩|q2
   ·linarith only[q3,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,q3,f5,q8]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,f5,q2]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,f5]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o7:=h.q.hv.1;have o9:=h.q.hc;have t1:=h.q.hi;have t6:=h.cz;have t7:=h.bi;have t9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,t7,t9,t6,o4,o1,av,hg,hs,hL,wax0,wax1,q2]
    ·linarith only[o9,o5,t1,t7,t9,t6,o4,um,ut,hg,ie,hs,hL,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,wax3,q2]
    ·linarith only[o9,o5,t1,t7,t9,t6,o4,um,ut,hg,ie,hs,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,t7,t9,t6,o4,o1,av,hg,hs,wax0,wax1,wax3,q2]
    ·linarith only[o9,o5,t1,t7,t9,t6,o4,um,ut,hg,ie,hs,wax0,wax1,wax3,q2]
   ·linarith only[o9,t1,h.q.hr,h.q.hs,t7,t6,o4,o1,un,ue,ie,hs,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o5,t1,o7,h.q.ha,h.b0,t9,t6,o4,o1,av,cm,hk,hL,lmu,g0x0,y,q2]
   ·linarith only[o5,t1,t7,t9,t6,o4,o1,ur,cm,ie,hs,rv,lmu,g0x0,y,q2]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q2|q2
    ·rcases step53 r (28) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,q2,q0]
    ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,q2,q0]
     ·rcases step53 r (30) with q1|q1
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q2,j4,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax1,q0,q9,q1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (22) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q2,q0]
    ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
      ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax2,q2,q0,q1,q4]
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q1,j7,f6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,q0,q1]
     ·rcases step53 k (21) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax2,q9,j4,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,uv,hg,high.eq,wax0,wax2,q0,q9,j4,q1]
   ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q9⟩
     ·linarith only[q2,q0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,av,hg,lm,high.w2,wax0,wax1,wax2,q9,q1]
      ·rcases h.uCases with q4|⟨q4,j7,f3,f6,f8⟩
       ·rcases splitGap53 h.modT (by decide) (10) with q7|q7
        ·rcases step53 p (18) with q6|q6
         ·rcases step53 a (1) with j8|j8
          ·linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,q9,q1,q7,q6,j8]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j9|j9
           ·linarith only[ay,j8,j9]
           ·rcases step53 k (26) with f1|f1
            ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q9,q7,q6,f1]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q4,q7,q6,f1]
         ·rcases step53 k (26) with j8|j8
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q1,q4,q7,j8]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9,q1,q4,q7,j8]
        ·rcases step53 k (26) with q6|q6
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q1,q4,q6]
         ·rcases h.vCases with j8|⟨j8,g8,y3,y4,g9,y5⟩
          ·rcases step53 T (46) with j9|j9
           ·rcases splitGap53 h.modT (by decide) (11) with f1|f1
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q9,q1,q4,q6,j8,f1]
            ·linarith only[un,j9,f1]
           ·rcases splitGap53 h.modT (by decide) (11) with f1|f1
            ·linarith only[q4,j9,f1]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q1,q4,q6,j8,f1]
          ·linarith only[un,q7,g9]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
        ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,uv,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q4,f3,q7]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q4,q7]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q8,j6,q0]
     ·rcases h.vCases with q1|⟨q1,j0,j5,j2,f9,g0⟩
      ·rcases step53 p (79) with q4|q4
       ·linarith only[h.q.hc,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6,q0,q1,q4]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q8,q0,q1,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j6,q0,q1,j0,g0]
    ·rcases h.vCases with q0|⟨q0,q9,j4,j1,f7,g7⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q9]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
     ·rcases h.cash67 with q0|⟨q0,q9⟩
      ·linarith only[q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q8,j6]
    ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
     ·rcases h.cash67 with q0|⟨q0,q9⟩
      ·linarith only[q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q8,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,q8⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,q2,q8]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1,f7⟩|⟨q0,q9,j4,j1,f7⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2,j0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q9,j1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q9,j1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q9,j1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q9,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,q8,j3⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.eq,high.w2,g0x0,g0x1,y,q8]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y]

theorem payCase72x32x90r1:Rules53 .g 32 ⟨10000003000,9790651988,-9398112841,2517571290,5158632878,-7676203768,-1687599160,0,373366108,11147237406,139567346,200628253,-2932850228,10,320568737,128292037,140633263⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f5,g2⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q5,f5,g2]
  ·rcases h.noGPay with q2|⟨q2,q8⟩|q2
   ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,ezr,erz,q3,q5,q2,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.cz,h.limit,h.pay.pos,ut,ez,q3,q5,q2,q0,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,j1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q5,q2,q0,j1,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q3,q5,q2,q0,j4,j1,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q5,q2,q0,j4,j1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[h.q.he.1,h.q.hv.2,q3,q2,j4,q4,vr,vw]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q3,q5,q2,q0,j4,j1,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·linarith only[q0,q7]
       ·linarith only[q9,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q2,q0,j1,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q2,q0,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[h.q.he.1,h.q.hv.2,q3,q2,j4,q4,vr,vw]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q3,q5,q2,q0,j4,j1,q1]
   ·rcases h.cash67 with q0|⟨q0,q9⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q3,q5,q9]
   ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ue,ezr,erz,q3,q5,q2,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,q2,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,j1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q4]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,q1,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,q1,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,erz,q3,q5,q0,j4,j1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q9,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q5,q0,j1,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q5,q0,q1]
  ·rcases h.fix with q2|⟨q2,q8,j3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,rb,ez,erz,q3,q5,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q3,q5,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,rb,ez,ezr,erz,q3,q5]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f5⟩|⟨q3,q5,f5⟩|⟨q3,q5⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,ie,q5,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,q2]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,q3,q5,q2,q0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,q2,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,ie,gr,q3,q5,q2]
  ·rcases id hp with q2|⟨q2,q8⟩|q2
   ·linarith only[q3,q2]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,q3,f5,q8]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,f5,q2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o7:=h.q.hv.1;have o9:=h.q.hc;have t1:=h.q.hi;have t6:=h.cz;have t8:=h.b0;have t9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,t8,t9,t6,o4,o1,av,hg,hs,hL,hX,wax0,wax1,q2]
    ·linarith only[o9,o5,t1,t8,t9,t6,o4,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,t8,t9,t6,o4,o1,av,hg,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[o9,o5,t1,t8,t9,t6,o4,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[o9,o5,t1,o7,h.q.ha,t8,t9,t6,o4,o1,av,hg,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[o9,o5,t1,t8,t9,t6,o4,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q2]
   ·linarith only[o9,o5,t1,h.q.hs,t8,t9,t6,o4,o1,ur,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o5,t1,o7,h.q.ha,t8,t9,t6,o4,o1,av,cm,hs,hL,hX,lmu,g0x0,y,q2]
   ·linarith only[o5,t1,t8,t9,t6,o4,o1,ur,cm,ie,hs,rv,lmu,xmu,g0x0,y,q2]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q2|q2
    ·rcases step53 r (28) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·rcases h.uCases with q1|⟨q1,j0,j5,j2,f9⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,yn,ya,hg,la,high.eq,wax0,wax1,q2,q0,q1]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q2,j5]
    ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,q2,q0]
     ·rcases step53 r (30) with q1|q1
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q2,j4,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax1,q0,q9,q1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q2,q0]
    ·rcases h.uCases with q0|⟨q0,q9,j4,j1,f7⟩
     ·rcases h.vCases with q1|⟨q1,j0,j5,j2,f9,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q2,q0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,q0,q1,j0]
     ·rcases step53 k (21) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,wax2,q9,j4,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,uv,hg,high.eq,wax0,wax1,wax2,q0,q9,j4,q1]
   ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q9⟩
     ·linarith only[q2,q0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,un,av,hg,lm,high.w2,wax0,wax1,wax2,q9,q1]
      ·rcases h.vCases with q4|⟨q4,j7,f3,f6,f8,g1⟩
       ·rcases h.uCases with q7|⟨q7,f0,g4,y1,g5⟩
        ·rcases splitGap53 h.modT (by decide) (10) with q6|q6
         ·rcases step53 p (18) with j8|j8
          ·rcases step53 a (1) with j9|j9
           ·linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,q9,q1,q6,j8,j9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f1|f1
            ·linarith only[ay,j9,f1]
            ·rcases step53 k (26) with g3|g3
             ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q9,q6,j8,g3]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q9,q4,q7,q6,j8,g3]
          ·rcases step53 k (26) with j9|j9
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q1,q7,q6,j9]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q9,q1,q4,q7,q6,j9]
         ·rcases step53 k (26) with j8|j8
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q1,q7,j8]
          ·rcases step53 T (46) with j9|j9
           ·rcases splitGap53 h.modT (by decide) (11) with f1|f1
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q9,q1,q4,q7,j8,f1]
            ·linarith only[un,j9,f1]
           ·rcases splitGap53 h.modT (by decide) (11) with f1|f1
            ·linarith only[q7,j9,f1]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q1,q4,q7,j8,f1]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
         ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pos,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q4,g4,q6]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q4,q6]
       ·linarith only[q2,f8]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,j6,q0]
     ·rcases h.vCases with q1|⟨q1,j0,j5,j2,f9,g0⟩
      ·rcases step53 p (79) with q4|q4
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6,q0,q1,q4]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q8,q0,q1,q4]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j6,q0,q1,j0,g0]
    ·rcases h.vCases with q0|⟨q0,q9,j4,j1,f7,g7⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q9]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q8,j6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
     ·rcases h.cash67 with q0|⟨q0,q9⟩
      ·linarith only[q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q8,j6]
    ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6⟩|⟨q2,q8,j3,j6,f4⟩|⟨q2,q8,j3,j6,f4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q8,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q8,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,q8⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,q2,q8]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1⟩|⟨q0,q9,j4,j1,f7⟩|⟨q0,q9,j4,j1,f7⟩
    ·rcases h.cash67 with q1|⟨q1,j0⟩
     ·linarith only[q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,q2,j0,q4]
      ·rcases h.vCases with q7|⟨q7,f0,g4,y1,g5,y9⟩
       ·rcases h.uCases with q6|⟨q6,f2,g6,y6,y8⟩
        ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,lm,high.eq,g0x0,g0x1,y,q2,j0,q4,q7,q6]
        ·rcases step53 T (18) with j8|j8
         ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,g0x1,y,q2,j0,q7,g6,j8]
         ·rcases step53 k (45) with j9|j9
          ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,ie,high.eq,high.w5,g0x0,g0x1,y,q2,j0,q4,j9]
          ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,lm,high.eq,g0x0,g0x1,y,j0,q7,g6,j9]
       ·linarith only[q0,g5]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q0,j1,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,g0x1,y,q2,q0,q9,j4,j1,q1]
    ·rcases h.vCases with q1|⟨q1,j0,j5,j2,f9,g0⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q0,q9,j1,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,j0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q9,j1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q9,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,q8,j3⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.w2,g0x0,g0x1,y,q2,q8,j3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
