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
theorem payCase72x32x136r3:MixRules62 .psi 32 ⟨40000003000,35514899452,-39999997000,9389619364,23277654616,-32667273580,-6548813508,0,742054630,25013806780,631498837,807947235,-12721661203,10,1336601715,0,735813184⟩ 125489314:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q5,f5,g0⟩|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
  ·rcases mix with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q1,q5,g0,j8]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q1,q5,g0,j8,f4]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
  ·rcases mix with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·rcases h.noGPay with q3|⟨q3,j2⟩|q3
    ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[q0,q6]
      ·rcases splitGap53 h.modT (by decide) (17) with q2|q2
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,un,ezr,erz,az,hz.hw,q1,q5,q4,q3,j5,q2]
       ·rcases step53 w (0) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,un,ezr,q1,q5,q4,q3,j5,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ezr,erz,az,q1,q5,q4,q3,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,ez,q1,q5,q4,q3,q0,q8]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q6,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q6]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q1,q5,q4,q3,q0,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,q9,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q1,q5,q4,q3,q0,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q1,q5,q4,q3,q0,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q1,q5,q4,q3,q0,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q3,q0,j1,j0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q1,q5,q4,q0,j1,j0]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.vCases with q2|⟨q2,j7,g1,g4,g6,y1⟩
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
         ·linarith only[q0,j4]
         ·linarith only[q8,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,q2,j4,f6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
        ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
         ·linarith only[q0,j4]
         ·linarith only[q8,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,f6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,q9]
        ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
         ·linarith only[q0,j4]
         ·linarith only[q8,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,f6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
        ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
         ·linarith only[q0,j4]
         ·linarith only[q8,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,f6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[h.q.he.1,h.q.hv.2,q1,q3,j1,q2,vr,vw]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q3,q0,j1,j0,q6]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.vCases with q2|⟨q2,j7,g1,g4,g6,y1⟩
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
         ·linarith only[q0,j4]
         ·linarith only[q8,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,q2,j4,f6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
        ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
         ·linarith only[q0,j4]
         ·linarith only[q8,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,f6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,q9]
        ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
         ·linarith only[q0,j4]
         ·linarith only[q8,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,f6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
        ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
         ·linarith only[q0,j4]
         ·linarith only[q8,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0,j0,q6,q2,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,f6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[h.q.he.1,h.q.hv.2,q1,q3,j1,q2,vr,vw]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q3,q0,j1,j0,q6]
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·linarith only[q3,q0]
     ·rcases splitGap53 h.modT (by decide) (17) with q6|q6
      ·rcases step53 k (7) with q2|q2
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,ezr,erz,az,q1,q5,q4,q8,q6,q2]
       ·rcases step53 T (65) with q9|q9
        ·rcases splitGap53 h.modT (by decide) (16) with j4|j4
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ur,ue,erz,az,q1,q5,q4,q8,q2,j4]
         ·linarith only[un,q9,j4]
        ·rcases splitGap53 h.modT (by decide) (16) with j4|j4
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q1,q5,q4,q8,q2,q9,j4]
         ·rcases step53 r (0) with f1|f1
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.floor,re,un,ezr,q1,q5,q4,q2,j4,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q1,q5,q4,q8,q2,j4,f1]
      ·rcases step53 w (0) with q2|q2
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,un,ue,ezr,erz,q1,q5,q4,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,ezr,erz,az,q1,q5,q4,q6,q2]
    ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q1,q5,q4,q3,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q1,q5,q4,q3,q8]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q6,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q6]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q5,q4,q0,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q1,q5,q4,q0,q6,q9,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,q6,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q6,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q6,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q6,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q6,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q1,q5,q4,q0,j1,j0]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q1,q5,q4,q0,j5,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q5,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q1,q5,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q1,q5,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q5,q4,q0,q2]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q1,q5,q4,q0,j5,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q5,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q1,q5,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q1,q5,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q5,q4,q0,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
   ·rcases h.noGPay with q3|⟨q3,j2⟩|q3
    ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.pay.pos,un,ezr,erz,az,hz.hw,q1,q5,q4,j3,q3,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.limit,h.pay.pos,ut,ez,q1,q5,q4,j3,q3,q0,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q1,q5,q4,j3,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,q1,q5,q4,j3,q3,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,ut,ez,ezr,erz,q1,q5,q4,j3,q0,j1,j0]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.vCases with q2|⟨q2,j7,g1,g4,g6,y1⟩
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,q1,q5,q4,j3,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,q1,q5,q4,j3,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ez,erz,q1,q5,q4,j3,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,q1,q5,q4,j3,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,q1,q5,q4,j3,q0,q9]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[h.q.he.1,h.q.hv.2,q1,q3,j1,q2,vr,vw]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,ut,ez,erz,q1,q5,q4,j3,q3,q0,j1,j0,q6]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,j3,q3,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,ut,ez,erz,q1,q5,q4,j3,q3,q0,j1,j0,q6]
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.pay.pos,h.pay.floor,un,ezr,erz,az,hz.hw,q1,q5,q4,j3,q8]
    ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,av,ezr,erz,q1,q5,q4,j3,q3,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q1,q5,q4,j3,q3,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q1,q5,q4,j3,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,j3,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,q1,q5,q4,j3,q0,j1,j0]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q1,q5,q4,j3,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,q1,q5,q4,j3,q0,q6,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,hz.hw,q1,q5,q4,j3,q0,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,hz.hw,q1,q5,q4,j3,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,hz.hw,q1,q5,q4,j3,q0,q6]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,q1,q5,q4,j3,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,q1,q5,q4,j3,q0,q6,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,hz.hw,q1,q5,q4,j3,q0,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,hz.hw,q1,q5,q4,j3,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q1,q5,q4,j3,q0,q6]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
  ·rcases mix with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·rcases h.fix with q3|⟨q3,j2,j6⟩
    ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q1,q5,q4,q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zeros60 with ⟨q6,j5⟩|⟨q6,j5⟩|⟨q6,j5,f2,f7⟩|⟨q6,j5,f2,f7⟩|⟨q6,j5,f2,f7⟩|⟨q6,j5,f2,f7⟩|⟨q6,j5,f2,f7⟩
      ·linarith only[q3,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q1,q5,q4,q0,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q3,f7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,f7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q1,q5,q4,q3,f2,f7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ez,ezr,q1,q5,q4,q0,f7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ez,ezr,erz,q1,q5,q4,f7]
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q1,q5,q4,q8]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
  ·rcases h.fix with q7|⟨q7,q4,j3⟩
   ·rcases mix with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9,f9⟩|⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,rb,ezr,erz,q1,q5,q7,j2]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
   ·rcases h.cash67 with q3|⟨q3,j2⟩
    ·linarith only[q7,q3]
    ·rcases mix with ⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0,f8⟩|⟨q0,q8⟩|⟨q0,q8,j1⟩|⟨q0,q8⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1⟩|⟨q0,q8⟩
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q1,q5,j2,q8]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
  ·rcases mix with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q1,q5,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q1,q5,q4,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q5,q7,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,f5⟩|⟨q1,q5,f5⟩|⟨q1,q5⟩
  ·rcases hf with q7|q7
   ·rcases costs53 mix hp with ⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uk,cm,hg,ie,lf,q5,q7,j2,q0]
     ·rcases h.bucket hg with q6|⟨q6,j5⟩|⟨q6,j5⟩|⟨q6,j5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q2|q2
       ·rcases h.vCases with q9|⟨q9,f0,g2,y3,g5,y6⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uk,ie,lf,q5,j2,q0,q6,q9]
        ·rcases step53 p (1278) with j4|j4
         ·rcases step53 w (-327) with f1|f1
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,uk,lf,q5,j2,q6,q9,g5,j4,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uk,q5,j2,q6,q2,q9,f0,f1]
         ·rcases step53 w (-328) with f1|f1
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,uk,lf,q5,j2,q0,q6,q9,g5,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uk,ie,q5,j2,q0,q6,q9,j4,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,ie,q5,j2,q0,q6,q2]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,ie,lf,q5,q7,j2,q6,j5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,uk,lf,q5,q7,j2,q6,j5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,uk,ie,lf,q5,q7,j2,q6,j5]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,ie,q5,q7,q3,j6]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
   ·rcases costs53 mix hp with ⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,q5,q7,j2]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,q5,q7,j6]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
  ·rcases h.far1 hg more q1 with q7|q7
   ·rcases costs53 mix hp with ⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩
    ·linarith only[q1,q3]
    ·rcases hf with q0|q0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,ie,q1,q5,j6,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q1,q5,j6,q0]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
   ·rcases hf with q3|q3
    ·rcases h.bucket hg with q0|⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8⟩
     ·linarith only[q7,q0]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q1,q5,q7,q3,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q1,q5,q3,q0,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,ie,q1,q5,q3,q0,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
    ·rcases h.bucket hg with q0|⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8⟩
     ·linarith only[q7,q0]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q5,q7,q3,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q5,q3,q0,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q5,q3,q0,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
  ·rcases costs53 mix hp with ⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q4]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,ie,gr,her,q1,f5,q4,j3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,f5,q7,q4]
  ·rcases costs53 mix hp with ⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q4]
   ·linarith only[q1,q7]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q1,f5,q4]
  ·rcases costs53 mix hp with ⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q4]
   ·linarith only[q1,q7]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q1,q5,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o9:=h.q.he.2;have t0:=h.q.hv.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have t4:=h.q.hi;have t6:=h.q.ha;have t9:=h.cz;have w1:=h.b0;have w3:=h.so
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
   ·rcases nu2 with q7|q7
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,hL,wax1,q7,q0,q8]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,hL,wax0,wax1,q3,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,q3,q0,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,hL,wax1,q7,q0,q8]
      ·linarith only[t2,o9,t4,t0,w1,w3,t9,o7,o4,un,av,hg,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,hL,wax1,q7,q0,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,q3,q0,j1]
   ·rcases nu2 with q7|q7
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax3,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t0,w1,w3,t9,o7,o4,un,av,hg,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax3,q3,q0,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax3,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax3,q3,q0,j1]
   ·rcases nu2 with q7|q7
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax3,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax3,q3,q0,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax3,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax3,q3,q0,j1]
   ·rcases nu2 with q7|q7
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q7,q0,q8]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,t4,h.q.hs,h.bi,w3,t9,o7,o4,re,av,uk,hs,rv,lmu2,g0x0,wax2,q7,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q7,q0,q8]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o9,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,t4,h.q.hs,h.bi,w3,t9,o7,o4,re,av,uk,hs,rv,lmu2,g0x0,wax2,q7,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax2,q7,q0,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,t4,h.q.hs,h.bi,w3,t9,o7,o4,re,av,uk,hs,rv,lmu,g0x0,wax2,q3,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax2,q7,q0,q8]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o9,t4,t1,w1,w3,t9,o7,o4,uv,hg,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,t4,h.bi,w3,t9,o7,o4,uk,ur,ue,hs,rv,g0x0,wax0,wax2,j1]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q7|q7
   ·rcases nu with q3|q3
    ·linarith only[o9,t4,t0,t6,w1,w3,t9,o7,o4,av,cm,hk,hL,lmu2,g0x0,y2,y,q7,q3]
    ·linarith only[o9,t4,w1,w3,t9,o7,o4,un,av,ue,cm,hs,rv,lmu2,g0x0,y2,y,q7,q3]
   ·rcases nu with q3|q3
    ·linarith only[o9,t4,t0,t6,w1,w3,t9,o7,o4,av,cm,hk,lmu2,lmu,g0x0,y2,y,q7,q3]
    ·linarith only[t4,w1,w3,t9,o7,ut,uv,ur,ue,cm,hs,rv,lmu2,g0x0,y2,y,q7,q3]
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
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·rcases splitGap53 h.q.hp (by decide) (14) with q3|q3
     ·rcases h.uCases with q0|⟨q0,q8,j1,j0,f8⟩
      ·rcases step53 r (28) with q6|q6
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,yn,ya,hg,la,high.eq,wax0,wax1,q4,q3,q0,q6]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q3,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ie,high.eq,g0x0,wax0,wax1,q4,q3]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3,j8]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·rcases step53 r (22) with q3|q3
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q3,q0]
     ·rcases h.uCases with q0|⟨q0,q8,j1,j0,f8⟩
      ·rcases h.vCases with q6|⟨q6,j5,f2,f7,g7,y4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,j3,q3,q0,q6]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
        ·linarith only[h.q.he.2,hg,high.eq,wax0,j5,f7,q2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax2,j3,q0,q6,j5,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,j3,q8,j1]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·rcases h.vCases with q3|⟨q3,j2,j6,j9,f9,g3⟩
     ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0,f8⟩|⟨q0,q8,j1,j0,f8⟩
      ·rcases h.cash67 with q6|⟨q6,j5⟩
       ·linarith only[q0,q6]
       ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,av,hg,high.eq,high.w2,wax0,wax1,wax2,j3,j5,q2]
        ·rcases h.uCases with q9|⟨q9,f0,g2,y3,g5⟩
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q3,j5,q2,q9]
         ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q3,j5,g2]
      ·rcases step53 p (53) with q6|q6
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q8,j0,q6]
       ·rcases step53 b (0) with q2|q2
        ·linarith only[h.q.hc,h.q.ha,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,q3,q0,j0,q6,q2]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,q0,q6,q2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q3,q0,q8,j0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q8,j0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q8,j0]
     ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0,f8⟩|⟨q0,q8,j1,j0,f8⟩
      ·linarith only[f9,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,q3,j2,g3,j0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,q3,j2,j1]
      ·linarith only[ie,high.w2,q3,j2,q8]
      ·linarith only[ie,high.w2,q3,j2,q8]
    ·linarith only[wax0,q7]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
     ·linarith only[wax0,q7]
     ·linarith only[wax0,q7]
     ·linarith only[wax0,q7]
     ·linarith only[wax0,q7]
     ·linarith only[wax0,q7]
     ·linarith only[wax0,q7]
     ·linarith only[wax0,q7]
     ·rcases h.mains60 high with ⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9,f9⟩|⟨q3,j2,j6,j9,f9⟩
      ·rcases h.cash67 with q0|⟨q0,q8⟩
       ·linarith only[q3,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q4,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q4,q3,j2,j6,j9]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,y7,q4,q3,j9]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,q3,j2,j9]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,q3,j2,j9]
    ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4,j3,j8,f4⟩
     ·rcases h.cash67 with q3|⟨q3,j2⟩
      ·linarith only[q7,q3]
      ·rcases extra with ⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1,_⟩|⟨q0,q8⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,j2,q8]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q7,q4,j3,j8,j2]
     ·rcases h.vCases with q3|⟨q3,j2,j6,j9,f9,g3⟩
      ·rcases extra with ⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1,_⟩|⟨q0,q8⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q7,q4,j8,q3,q8]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,j2]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q7,q4,j8,j2]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q7,q4,j8,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q7|⟨q7,q4,j3,j8,f4,y5⟩
   ·rcases hb2 g0x0 with q3|⟨q3,j2⟩|q3
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q3]
    ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q3,j2]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0,f8⟩|⟨q0,q8,j1,j0,f8⟩
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[q0,q6]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
       ·rcases step53 k (45) with q9|q9
        ·rcases splitGap53 h.modT (by decide) (5) with j4|j4
         ·rcases step53 w (85) with f1|f1
          ·linarith only[h.q.ha,high.eq,g0x0,q3,q9,f1]
          ·linarith only[h.q.hL,h.bi,h.cz,av,ie,lm,high.eq,g0x0,g0x1,y,y2,q7,q3,j5,q2,j4,f1]
         ·rcases step53 w (85) with f1|f1
          ·linarith only[h.q.ha,high.eq,g0x0,q3,q9,f1]
          ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,av,lm,high.eq,g0x0,g0x1,y,y2,q7,q3,q2,j4,f1]
        ·rcases step53 T (28) with j4|j4
         ·rcases step53 r (42) with f1|f1
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,g0x0,f1]
          ·rcases h.uCases with f3|⟨f3,g8,g9,y0,o0⟩
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,lm,high.eq,g0x0,g0x1,y,y2,q7,j5,q9,f1,f3]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,q2,g9]
         ·rcases splitGap53 h.modT (by decide) (7) with f1|f1
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,lm,g0x0,q2,j4,f1]
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pos,av,lm,high.eq,g0x0,g0x1,y,y2,q7,q9,f1]
       ·rcases h.uCases with q9|⟨q9,f0,g2,y3,g5⟩
        ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,lm,high.eq,g0x0,g0x1,y,y2,q7,q3,j5,q2,q9]
        ·rcases step53 T (18) with j4|j4
         ·rcases step53 p (1) with f1|f1
          ·rcases step53 k (45) with f3|f3
           ·linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,q3,j5,q9,j4,f1,f3]
           ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,g0x1,y,y2,q7,j5,q9,j4,f1,f3]
          ·rcases step53 k (45) with f3|f3
           ·linarith only[h.q.hL,h.q.hv.1,h.bi,h.cz,um,ie,high.eq,high.w5,g0x0,g0x1,y,y2,q3,j5,q2,j4,f3]
           ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,g0x1,y,y2,q7,j5,g2,j4,f3]
         ·rcases step53 k (45) with f1|f1
          ·linarith only[h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,ie,high.eq,high.w5,g0x0,g0x1,y,y2,q3,j5,q2,f1]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,lm,high.eq,g0x0,g0x1,y,y2,q7,j5,q2,g2,f1]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q6|q6
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q6]
      ·rcases step53 r (42) with q2|q2
       ·linarith only[h.q.ha,high.eq,g0x0,q8,q6,q2]
       ·rcases step53 e (0) with q9|q9
        ·rcases splitGap53 h.q.hp (by decide) (21) with j4|j4
         ·linarith only[q2,q9,j4]
         ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q7,q3,q0,q8,j0,j4]
        ·rcases step53 k (45) with j4|j4
         ·linarith only[h.q.hL,h.bi,h.cz,h.pay.pos,ut,high.eq,g0x0,g0x1,y,y2,q7,q3,q0,j1,q2,q9,j4]
         ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q7,q0,j1,j0,q9,j4]
     ·rcases step53 b (0) with q6|q6
      ·rcases step53 i (0) with q2|q2
       ·rcases step53 k (45) with q9|q9
        ·linarith only[lm,high.eq,g0x0,q7,q3,q8,q2,q9]
        ·rcases step53 p (32) with j4|j4
         ·rcases step53 w (85) with f1|f1
          ·linarith only[h.q.he.2,high.eq,g0x0,q7,q3,j0,q2,q9,j4,f1]
          ·rcases h.highCash64 high with ⟨f3,g8⟩|f3|⟨f3,g8,g9,y0⟩|⟨f3,g8,g9,y0⟩
           ·linarith only[q0,f3]
           ·linarith only[lm,high.eq,g0x0,q7,q8,q2,f1,f3]
           ·linarith only[h.q.hL,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q7,q3,q0,q8,q6,q2,f1,g9,y0]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q7,q0,q6,q9,g8,y0]
         ·rcases step53 r (42) with f1|f1
          ·linarith only[h.q.ha,lm,high.eq,high.w2,g0x0,q8,q2,f1]
          ·rcases step53 w (85) with f3|f3
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q7,q0,j0,q6,q9,f1,f3]
           ·linarith only[h.q.hL,h.q.hi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q7,q0,q8,q6,q9,j4,f3]
       ·linarith only[h.q.he.2,q7,q8,q2]
      ·linarith only[h.q.he.2,h.bi,q7,q8,q6]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q3,q0,q8,j0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q3,q0,q8,j0]
   ·rcases hb2 g0x0 with q3|⟨q3,j2⟩|q3
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q7,q4,y5,q3]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q7,q4,y5,q3,j2]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0,f8⟩|⟨q0,q8,j1,j0,f8⟩
     ·linarith only[f4,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,q7,q4,y5,q3,j0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q7,q4,j1]
     ·linarith only[ie,high.w2,q7,q4,q8]
     ·linarith only[ie,high.w2,q7,q4,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q7|⟨q7,q4,j3⟩|q7
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q7]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2,q7,q4]
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]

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
theorem payCase72x32x170r11:MixRules62 .aux 32 ⟨40000003000,16341214572,-39999997000,9689104149,21744602718,31433706467,206204487,0,9476556034,120,1097540355,2195080901,-20094063849,4845650084,1531073502,0,206182762⟩ 807608346:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q5,f5,g0⟩|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
  ·rcases mix with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ezr,kz,q1,q5,g0,j8]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,uk,ezr,kz,q1,q5,g0,j8,f4]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
  ·rcases mix with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·rcases h.noGPay with q3|⟨q3,j2⟩|q3
    ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,av,ezr,erz,q1,q5,q4,q3,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,q1,q5,q4,q3,q0,q8]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j1,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,j5,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,j0]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,q3,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,j5,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q1,q5,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q2]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,j5,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.floor,av,ezr,erz,q1,q5,q4,q8]
    ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,erz,az,q1,q5,q4,q3,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,q1,q5,q4,q3,q0,q8]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j1,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,q1,q5,q4,q6,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q6]
     ·rcases h.neg hz with q6|⟨q6,j5⟩
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,q1,q5,q4,q9,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q9]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q6,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j1,j0]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,j5,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,q1,q5,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q1,q5,q4,q2,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q1,q5,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q5,q4,q2]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,j5,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q5,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q5,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q5,q4,q0,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,un,rb,ezr,hz.hw,q1,q5,q4,j3]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
  ·rcases mix with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·rcases h.fix with q3|⟨q3,j2,j6⟩
    ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q1,q5,q4,q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,ut,erz,q1,q5,q4,q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q1,q5,q4,j6]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
  ·rcases h.fix with q7|⟨q7,q4,j3⟩
   ·rcases mix with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9,f9⟩|⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,rb,erz,q1,q5,q7,j2]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
   ·rcases h.cash67 with q3|⟨q3,j2⟩
    ·linarith only[q7,q3]
    ·rcases mix with ⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0,f8⟩|⟨q0,q8⟩|⟨q0,q8,j1⟩|⟨q0,q8⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1⟩|⟨q0,q8⟩
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q1,q5,j2,q8]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
  ·rcases mix with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·linarith only[q1,q7]
   ·rcases h.vCases with q3|⟨q3,j2,j6,j9,f9,g3⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q6|q6
      ·linarith only[h.q.hv.1,ez,kwz,q1,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,kwz,q5,j3,q3,q0,q6]
     ·rcases h.uCases with q6|⟨q6,j5,f2,f7,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
       ·linarith only[h.q.hv.1,ez,kwz,q1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,kwz,q5,j3,q3,q0,q6,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,kwz,q1,q5,j3,q3,q8,q6,f2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
     rcases h.neg hz with q0|⟨q0,q8⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q1,q5,j3,q3,j9,g3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q1,q5,j3,q3,g3,q8]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.pay.pos,ut,uv,uk,kz,kwz,q1,q5,q4,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,uk,kz,kwz,q5,q7,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,f5⟩|⟨q1,q5,f5⟩|⟨q1,q5⟩
  ·rcases hf with q7|q7
   ·rcases costs53 mix hp with ⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,q5,q7,j2]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,q5,q7,q3,j6]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
   ·rcases costs53 mix hp with ⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q1,q5,q7,j2]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q1,q5,q7,j6]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
  ·rcases h.far1 hg more q1 with q7|q7
   ·rcases costs53 mix hp with ⟨q3,j2⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩
    ·linarith only[q1,q3]
    ·rcases hf with q0|q0
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,q1,q5,j6,q0]
     ·rcases splitGap53 h.q.hp (by decide) (17) with q6|q6
      ·linarith only[h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,q1,q5,j6,q0,q6]
      ·rcases h.uCases with q2|⟨q2,j7,g1,g4,g6⟩
       ·rcases h.bucket hg with q9|⟨q9,f0⟩|⟨q9,f0⟩|⟨q9,f0⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,q1,q5,j6,q6,q2,q9]
        ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,q1,q5,j6,q0,q2,q9,f0]
        ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,q1,q5,j6,q0,q2,q9,f0]
        ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,q1,q5,j6,q0,q2,q9,f0]
       ·linarith only[h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,cm,hg,ie,q1,q5,j6,q0,j7,g1]
    ·linarith only[q1,q3]
    ·linarith only[q1,q3]
   ·rcases hf with q3|q3
    ·rcases h.bucket hg with q0|⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8⟩
     ·linarith only[q7,q0]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q5,q7,q3,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q5,q3,q0,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q5,q3,q0,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
    ·rcases h.bucket hg with q0|⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8⟩
     ·linarith only[q7,q0]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,q1,q5,q7,q3,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,q1,q5,q3,q0,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j5⟩|⟨q6,j5,f2⟩|⟨q6,j5,f2⟩|⟨q6,j5⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,q1,q5,q3,q0,q8,f2]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
  ·rcases costs53 mix hp with ⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q4]
   ·rcases hf with q3|q3
    ·linarith only[h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q1,f5,q4,j3,q3]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,ef,q1,f5,q4,j3,q3]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,f5,q7,q4]
  ·rcases costs53 mix hp with ⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q4]
   ·linarith only[q1,q7]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,q1,f5,q4]
  ·rcases costs53 mix hp with ⟨q7,q4⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩
   ·linarith only[q1,q7]
   ·linarith only[q1,q4]
   ·linarith only[q1,q7]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,q1,q5,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o8:=h.q.he.1;have t0:=h.q.hv.1;have t2:=h.q.hc;have t4:=h.q.hi;have t5:=h.q.hr;have t6:=h.q.ha;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t5;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q7|q7
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,hL,wax1,q7,q0,q8]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax1,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,hL,wax0,wax1,q3,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,q3,q0,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,hL,wax1,q7,q0,q8]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hk,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax1,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,hL,wax1,q7,q0,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,q3,q8,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,q3,q0,j1]
   ·rcases nu2 with q7|q7
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax3,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hk,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax3,q3,q0,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax3,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax3,q3,q0,j1]
   ·rcases nu2 with q7|q7
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax3,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,ut,av,hg,ie,hk,lmu2,wax0,wax3,q7,q3,q0,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax1,wax3,q7,q0,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax1,wax3,q3,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax3,q3,q0,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax1,wax3,q7,q0,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax1,wax3,q7,q0,j0]
      ·rcases step53 w (10) with q6|q6
       ·rcases h.fix with q2|⟨q2,j7,g1⟩
        ·rcases h.vCases with q9|⟨q9,f0,g2,y3,g5,y6⟩
         ·linarith only[t2,o8,w0,t9,o7,ut,hg,ie,hk,wax1,wax3,q7,q0,j0,q6,q2,q9]
         ·have vr:=hv q9
          rcases splitGap53 h.q.hp (by decide) (7) with j4|j4
          ·linarith only[h.q.he.2,h.q.hv.2,hg,q7,q0,q9,j4]
          ·linarith only[t2,t4,w0,t9,o7,o4,ie,hk,g0x0,wax1,wax3,j0,q6,q9,y6,j4]
        ·rcases h.cash67 with q9|⟨q9,f0⟩
         ·linarith only[q2,q9]
         ·rcases step53 T (9) with j4|j4
          ·rcases h.uCases with f1|⟨f1,o1,y8,o2,o3⟩
           ·linarith only[t2,o8,t6,w0,t9,o7,hg,ie,hk,wax1,wax3,q7,q0,j0,q6,j7,f0,f1]
           ·rcases splitGap53 h.modT (by decide) (1) with f3|f3
            ·linarith only[t2,o8,w0,t9,um,hg,ie,hk,wax1,wax3,q7,q0,j0,q6,j7,f0,y8,f3]
            ·linarith only[j4,f1,f3]
          ·linarith only[t2,o8,w0,t9,o7,um,hg,ie,hk,wax1,wax3,q7,q0,j0,q6,j7,j4]
       ·rcases step53 k (5) with q2|q2
        ·rcases step53 e (0) with q9|q9
         ·linarith only[t0,h.b0,w3,ie,q6,q2,q9]
         ·linarith only[t2,t0,h.q.hv.2,w0,w3,t9,o7,um,ut,hk,g0x0,wax1,wax3,j0,q6,q9]
        ·linarith only[t2,t4,w0,t9,o7,um,ut,uv,ie,hk,g0x0,wax1,wax3,j0,q6,q2]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax3,q3,q0,j1]
   ·rcases nu2 with q7|q7
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax2,q7,q0,q8]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o8,t4,t5,w0,t9,o7,o4,un,av,uk,ie,hs,lmu2,g0x0,wax2,q7,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax2,q7,q0,q8]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o8,t0,t6,w0,w3,t9,o7,o4,av,hg,ie,hs,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o8,t4,t5,w0,t9,o7,o4,un,av,uk,ie,hs,lmu2,g0x0,wax2,q7,j1]
    ·rcases nu with q3|q3
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax2,q7,q0,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,ut,av,hg,ie,hk,lmu,wax0,wax2,q7,q3,q0,j0]
      ·linarith only[t2,o8,t4,t5,w0,t9,o7,o4,un,av,uk,ie,hs,lmu,g0x0,wax2,q3,j1]
     ·rcases eqn2 with ⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax2,q7,q0,q8]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,um,ut,hg,ie,hk,wax0,wax2,q7,q0,j0]
      ·linarith only[t2,o8,t4,w0,t9,o7,o4,un,uk,ue,ie,hk,g0x0,wax0,wax2,j1]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q7|q7
   ·rcases nu with q3|q3
    ·linarith only[o8,t0,t5,t6,w0,w3,t9,o7,o4,av,cm,ie,hs,lmu2,g0x0,y2,y,q7,q3]
    ·linarith only[o8,t5,t6,w0,w3,t9,o7,o4,av,cm,ie,hs,rv,lmu2,g0x0,y2,y,q7,q3]
   ·rcases nu with q3|q3
    ·linarith only[o8,t5,w0,w3,t9,o7,o4,un,av,cm,ie,hs,rv,lmu,g0x0,y2,y,q7,q3]
    ·rcases h.bucket hg with q0|⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8⟩
     ·linarith only[g0x0,q0]
     ·linarith only[o8,t4,w0,t9,o7,o4,un,uk,ue,ie,hk,lmu2,g0x0,y2,y,q7,q3,q8]
     ·rcases nearDiv53 nuq2 with q6|⟨q6,j5⟩
      ·linarith only[o8,h.b0,w0,w3,t9,o7,um,ut,ie,hk,lmu2,y2,y,q7,q3,q0,q8,q6]
      ·linarith only[o8,t4,w0,t9,o7,o4,un,uk,ue,ie,hk,y2,y,q3,q0,q8,q6,j5]
     ·linarith only[o8,h.q.hK,h.b0,w0,t9,o7,o4,uk,ue,cm,ie,hk,lmu2,y2,y,q7,q3,q8]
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
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,q4]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax3,j8]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·rcases step53 r (22) with q3|q3
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q3,q0]
     ·rcases h.uCases with q0|⟨q0,q8,j1,j0,f8⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
       ·rcases h.vCases with q2|⟨q2,j7,g1,g4,g6,y1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax2,j3,q3,q0,q6,q2]
        ·linarith only[h.q.he.2,hg,high.eq,wax0,q6,j7,g4]
       ·rcases step53 w (42) with q2|q2
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,j3,q0,q6,q2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,j3,q0,q2]
      ·rcases step53 k (21) with q6|q6
       ·rcases step53 e (0) with q2|q2
        ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,j1,q6,q2]
        ·linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax2,j3,q8,j1,q2]
       ·rcases h.fix with q2|⟨q2,j7,g1⟩
        ·linarith only[q8,q2]
        ·rcases h.cash67 with q9|⟨q9,f0⟩
         ·linarith only[q8,q9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax2,j3,j1,q6,j7,f0]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
   ·rcases extra with ⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3⟩|⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3⟩|⟨q7,q4,j3,_⟩|⟨q7,q4⟩
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·linarith only[wax0,q7]
    ·rcases h.mains60 high with ⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9,f9⟩|⟨q3,j2,j6,j9,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·linarith only[q3,q0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q8]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·rcases step53 p (53) with q6|q6
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j2,j9,q0,q6]
       ·linarith only[h.q.hc,h.q.ha,h.bi,h.cz,ut,hg,ie,lm,high.eq,high.w2,wax0,wax1,wax2,j3,q3,q0,q6]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,j3,q3,j2,j9,q0]
     ·rcases h.vCases with q0|⟨q0,q8,j1,j0,f8,y9⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q3,j2,j9,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j6,q0,q8]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q3,j2,j9]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q3,j2,j9]
    ·linarith only[wax0,q7]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4,j3,j8,f4⟩
     ·rcases h.cash67 with q3|⟨q3,j2⟩
      ·linarith only[q7,q3]
      ·rcases extra with ⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1,_⟩|⟨q0,q8⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,y7,j2,q8]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q7,j8,j2]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q7,j8,j2]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q7,q4,j8,j2]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[wax0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q7,q4,j8,j2]
    ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4,j3,j8,f4⟩
     ·rcases h.cash67 with q3|⟨q3,j2⟩
      ·linarith only[q7,q3]
      ·rcases extra with ⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1⟩|⟨q0,q8,j1,_⟩|⟨q0,q8⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,j2,q8]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q7,j8,j2]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q7,j8,j2]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q7,q4,j8,j2]
     ·rcases extra with ⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6⟩|⟨q3,j2,j6,_⟩|⟨q3,j2⟩
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[ge8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q7,q4,j8,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,g0x0,g0x1,y,y2]

theorem payCase72x32x214r1:MixRules62 .skip 32 ⟨40000003000,40000003000,-30861891746,5084580538,24392237421,31073967591,-10885502214,798575016,4881713837,120,775158632,200,-7552515981,10,0,1122967437,464845986⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q5,f5,g0⟩|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,yn,erz,kwz,f5,g0]
  ·rcases h.noGPay with q7|⟨q7,q4⟩|q7
   ·rcases h.zeros60 with ⟨q3,j2⟩|⟨q3,j2⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9⟩|⟨q3,j2,j6,j9⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,yn,ezr,erz,az,q1,q5,q7,q8]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ay,q1,q5,q7,q3,j2]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
     ·linarith only[q3,q0]
     ·linarith only[j2,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,yn,erz,q1,q5,q7,q3,j9,q0]
     ·rcases step53 a (10) with q6|q6
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q2|q2
       ·rcases step53 r (3) with q9|q9
        ·rcases splitGap53 h.q.hp (by decide) (1) with j4|j4
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ay,ez,erz,q1,q5,q3,q0,j4]
         ·linarith only[h.q.he.1,q9,j4]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ay,erz,q1,q5,q7,q3,q0,q2,q9]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,q1,q5,q3,q0,q6,q2]
      ·rcases step53 r (4) with q2|q2
       ·linarith only[h.q.hv.1,h.q.hv.2,h.limit,q6,q2]
       ·rcases splitGap53 h.q.hp (by decide) (2) with q9|q9
        ·linarith only[h.q.hv.1,ez,erz,q1,q7,q6,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,ut,ay,erz,az,q1,q5,q7,q3,q9]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,ut,yn,ay,erz,q1,q5,q3,j6,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q0]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
     ·linarith only[q3,q0]
     ·linarith only[j2,q0]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[j2,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,yn,ezr,erz,q1,q5,q7,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,hz.hw,q1,q5,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,j5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,yn,erz,q1,q5,q7,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[j2,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,yn,ezr,erz,q1,q5,q7,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,q1,q5,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ay,erz,hz.hw,q1,q5,q3,q6,j5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,yn,erz,q1,q5,q7,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,yn,erz,hz.hw,q1,q5,q7,q3,j9,q0]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[j2,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,yn,ezr,erz,q1,q5,q7,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,q1,q5,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ay,erz,hz.hw,q1,q5,q3,q6,j5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,yn,erz,q1,q5,q7,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,ut,yn,ay,erz,hz.hw,q1,q5,q3,j6,j9]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
     ·linarith only[q3,q0]
     ·linarith only[j2,q0]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[j2,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,yn,ezr,erz,q1,q5,q7,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,q1,q5,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,j5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,q1,q5,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[j2,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,yn,ezr,erz,q1,q5,q7,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q0,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ay,erz,hz.hw,q1,q5,q3,q6,j5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,q1,q5,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,q1,q5,q3,j9,q0]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[j2,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,yn,ezr,erz,q1,q5,q7,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q0,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ay,erz,hz.hw,q1,q5,q3,q6,j5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,q1,q5,q3,j9,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q0]
    ·rcases h.vCases with q0|⟨q0,q8,j1,j0,f8,y9⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q3,q6]
      ·linarith only[j2,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[j2,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,yn,erz,q1,q5,q7,q3,j9,q0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,q1,q5,q3,j9,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,j7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,q1,q5,q3,j9,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[j2,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,yn,erz,q1,q5,q7,q3,j9,q0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q2,j7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,q1,q5,q3,j9,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,q1,q5,q3,j9,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q3,q2]
       ·linarith only[j2,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,yn,erz,q1,q5,q7,q3,j9,q0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q2,j7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,q1,q5,q3,j9,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,q1,q5,q3,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[h.q.he.1,h.q.hv.2,q1,q7,j6,q0,vr,vw]
   ·rcases h.cash67 with q3|⟨q3,j2⟩
    ·linarith only[q7,q3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,yn,erz,q1,q5,j2]
   ·rcases h.uCases with q3|⟨q3,j2,j6,j9,f9⟩
    ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩|⟨q0,q8,j1,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,yn,erz,az,q1,q5,q7,q3,j5]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,uv,ay,ezr,q1,q5,q7,q8]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j0,q6]
      ·rcases step53 a (10) with q2|q2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q9|q9
        ·rcases step53 r (3) with j4|j4
         ·rcases splitGap53 h.q.hp (by decide) (1) with f1|f1
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ay,ez,erz,q1,q5,q3,q6,f1]
          ·linarith only[h.q.he.1,j4,f1]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,q6,q9,j4]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,erz,q1,q5,q3,q6,q2,q9]
       ·rcases step53 r (4) with q9|q9
        ·linarith only[h.q.hv.1,h.q.hv.2,h.limit,q2,q9]
        ·rcases splitGap53 h.q.hp (by decide) (2) with j4|j4
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.pole.1,ay,ez,erz,ar,q1,q5,q3,q6,q9,j4]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ay,erz,az,q1,q5,q3,j4]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,j5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,yn,ay,erz,q1,q5,q3,j1,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q6]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q8,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.pay.pole.1,yn,erz,hz.hw,q1,q5,q3,q6,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,j7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j1,j0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j5,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2,j7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j1,j0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2,j7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j1,j0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q6]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pole.1,yn,ay,erz,hz.hw,q1,q5,q3,j1,j0]
     ·rcases h.vCases with q6|⟨q6,j5,f2,f7,g7,y4⟩
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,f0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j7,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9,f0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j0,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9,f0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,yn,q1,q5,q7,q3,j0,q6,j5,vr]
     ·rcases h.vCases with q6|⟨q6,j5,f2,f7,g7,y4⟩
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j7⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q8,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,f0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j7,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9,f0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q8,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,yn,erz,q1,q5,q3,j0,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9,f0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ay,erz,q1,q5,q3,j0,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q9]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ay,erz,q1,q5,q3,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,yn,q1,q5,q3,j0,q6,j5,vr,vw]
    ·rcases h.fix with q0|⟨q0,q8,j1⟩
     ·linarith only[j2,q0]
     ·rcases h.cash67 with q6|⟨q6,j5⟩
      ·linarith only[j2,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ay,ezr,erz,az,q1,q5,q7,q3,j5]
  ·rcases h.fix with q7|⟨q7,q4,j3⟩
   ·rcases h.noGPay with q3|⟨q3,j2⟩|q3
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,ay,erz,az,q1,q5,q7,q3]
    ·linarith only[q7,q3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,ut,yn,erz,az,q1,q5,q7,q3]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,h.pay.floor,yn,ezr,erz,q1,q5,j3]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,yn,rb,ezr,erz,q1,q5]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,uv,av,uk,ay,kz,kwz,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,f5⟩|⟨q1,q5,f5⟩|⟨q1,q5⟩
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,av,uk,ay,cm,hg,ie,gr,q5]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,av,ay,cm,hg,ie,gr,q1,q5]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,av,ay,cm,hg,ie,ef,gr,q1,f5]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,um,ut,av,ay,cm,hg,ie,gr,hw,q1,f5]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,um,ut,av,ay,cm,hg,ie,gr,hw,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o8:=h.q.he.1;have t0:=h.q.hv.1;have t2:=h.q.hc;have t4:=h.q.hi;have t9:=h.cz;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q7|q7
    ·linarith only[t2,o8,t4,t0,h.q.ha,w1,w3,t9,o7,o4,av,yn,hg,hs,hX,wax0,wax1,q7]
    ·linarith only[t2,o8,t4,w1,w3,t9,o7,um,ut,av,ay,hg,ie,hs,hX,wax0,wax1,q7]
   ·rcases nu with q7|q7
    ·linarith only[t2,o8,t4,t0,h.q.ha,w1,w3,t9,o7,o4,av,yn,hg,hs,wax0,wax2,wax3,q7]
    ·linarith only[t2,o8,t4,w1,w3,t9,o7,um,ut,av,ay,hg,ie,hs,wax0,wax2,wax3,q7]
   ·rcases nu with q7|q7
    ·linarith only[t2,o8,t4,t0,h.q.ha,w1,w3,t9,o7,o4,av,yn,hg,hs,wax0,wax2,wax3,q7]
    ·linarith only[t2,o8,t4,w1,w3,t9,o7,um,ut,av,ay,hg,ie,hs,wax0,wax2,wax3,q7]
   ·linarith only[t2,o8,t4,h.q.hr,h.q.hs,t9,o7,o4,ur,yn,ie,hs,g0x0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q7|q7
   ·linarith only[o8,t4,t0,h.q.ha,w1,w3,t9,o7,o4,av,ur,yn,cm,hs,xmu,g0x0,y,q7]
   ·linarith only[o8,t4,h.q.hr,w1,w3,t9,o7,o4,ur,yn,cm,hs,rv,xmu,g0x0,y,q7]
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,ie,la,hw,high.eq,wax0,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,la,high.eq,wax0,wax1]
   ·rcases step53 r (25) with q7|q7
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,ie,high.eq,wax0,wax2,wax3,q7]
    ·rcases h.uCases with q3|⟨q3,j2,j6,j9,f9⟩
     ·rcases step53 a (0) with q0|q0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,high.eq,g0x0,wax0,wax2,wax3,q7,q0]
      ·rcases step53 k (19) with q6|q6
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,g0x0,wax0,wax2,wax3,q7,q3,q6]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,ie,high.eq,wax0,wax2,wax3,q3,q0,q6]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax2,wax3,j2,j6]
   ·rcases step53 r (22) with q7|q7
    ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q7,q3]
    ·rcases h.uCases with q3|⟨q3,j2,j6,j9,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,q7,q3,q0]
      ·rcases step53 w (42) with q6|q6
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q0,q2]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q3,q0,q6,q2]
       ·rcases step53 k (21) with q2|q2
        ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q0,q2]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q6,q2]
     ·rcases step53 k (21) with q0|q0
      ·rcases step53 e (0) with q6|q6
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,j6,q0,q6]
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax1,wax2,j2,j6,q0,q6]
      ·rcases h.fix with q6|⟨q6,j5,f2⟩
       ·linarith only[j2,q6]
       ·rcases h.cash67 with q2|⟨q2,j7⟩
        ·linarith only[j2,q2]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,um,ay,high.eq,g0x0,wax0,wax1,wax2,j6,q0,j5,j7]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4,j3,j8,f4⟩
     ·rcases h.cash67 with q3|⟨q3,j2⟩
      ·linarith only[q7,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,yn,ie,lm,high.eq,high.w2,g0x0,wax0,y7,j2]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,yn,ie,high.eq,high.w2,g0x0,wax0,y7,q7,j8,q3]
      ·rcases step53 p (239) with q0|q0
       ·rcases h.vCases with q6|⟨q6,j5,f2,f7,g7,y4⟩
        ·linarith only[h.q.hc,h.q.hX,h.cz,ut,ay,ie,high.eq,g0x0,wax0,y7,q7,q4,j8,q3,q0,q6]
        ·linarith only[h.q.hv.2,ie,high.eq,g0x0,wax0,j8,q3,q0,q6,j5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,yn,ie,high.eq,g0x0,wax0,y7,q7,q4,q3,q0]
     ·rcases h.vCases with q3|⟨q3,j2,j6,j9,f9,g3⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,lm,high.eq,high.w5,g0x0,wax0,y7,q7,q4,j8,q3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q3,j2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,q7,q4,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,q7,q4,j8]
    ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8⟩|⟨q7,q4,j3,j8,f4⟩|⟨q7,q4,j3,j8,f4⟩
     ·rcases h.cash67 with q3|⟨q3,j2⟩
      ·linarith only[q7,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,j2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,yn,high.eq,high.w2,g0x0,wax1,ge8,q7,q4,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,q7,q4,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax1,ge8,q7,q4,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax1,ge8,q7,q4,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q7|⟨q7,q4,j3⟩|q7
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,high.eq,g0x0,g0x1,y,q7]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,lm,high.w2,g0x0,g0x1,y,q7,j3]
   ·linarith only[h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,h.pay.floor,ut,av,yn,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,lm,la,high.eq,high.w2,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
