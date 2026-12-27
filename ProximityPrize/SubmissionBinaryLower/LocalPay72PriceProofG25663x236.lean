import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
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
theorem pay71PriceProofG25663x163:MixRules62 .psi 512 ⟨17020467237,19243717980,-17922038227,3163826564,11836189436,-15000000000,-2543346116,0,30000000000,30000005000,359870434,538241701,-6425298173,1365518499,652571225,0,0⟩ 635836545:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,j7,f7,g5⟩|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·rcases mix with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q3,j7,j8]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q3,j7,j8,f6]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,q3,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.floor,re,ur,ezr,erz,az,hz.hw,q3,q6,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9,g0⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,q3,q4,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,re,ez,ezr,erz,az,hz.hw,q3,q4,q2,j0,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,q6,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q1,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j2,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.limit,ut,erz,q3,q1,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero66 with q5|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·rcases h.zero67plus with j5|j5|j5|j5|⟨j5,f9⟩|j5|j5|j5
        ·linarith only[q1,j5]
        ·linarith only[q6,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,ut,erz,hz.hw,q3,q1,q2,q8,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q5,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j2,j4,q2,q5,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
       ·rcases h.zero67plus with j5|j5|j5|j5|⟨j5,f9⟩|j5|j5|j5
        ·linarith only[q1,j5]
        ·linarith only[q6,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,q2,q5,f2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q5,j5,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j2,j4,q2,q5,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q5,q8]
       ·rcases h.zero67plus with j5|j5|j5|j5|⟨j5,f9⟩|j5|j5|j5
        ·linarith only[q1,j5]
        ·linarith only[q6,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,ut,ezr,erz,q3,q1,j4,q2,q5,q8,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q5,j5,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j2,j4,q2,q5,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
       ·rcases h.zero67plus with j5|j5|j5|j5|⟨j5,f9⟩|j5|j5|j5
        ·linarith only[q1,j5]
        ·linarith only[q6,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q5,q8,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q5,j5,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j2,j4,q2,q5,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,j5]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,ut,erz,hz.hw,q3,q1,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,q3,q1,q2,q5,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,re,ut,erz,q3,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,q3,q1,j4,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j2,q2,q5,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,q3,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,q3,q1,j2,j4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,ut,ez,ezr,erz,q3,q1,j2,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,re,ut,ue,erz,q3,q1,q2,j0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q5]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,q3,q1,j4,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,re,ut,ue,erz,q3,q1,q2,j0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q5]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,q3,q1,j4,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,q3,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9,g0⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,q3,q4,q2,j0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,q3,q1,j2,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,q3,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9,g0⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,q3,q4,q2,j0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q1,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,q3,q1,j2,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases mix with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q9,j6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q4,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7,f7⟩|⟨q3,j7,f7⟩|⟨q3,j7⟩
  ·rcases hf with q4|q4
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,uv,av,uk,cm,hg,ie,q4,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,q3,q4,j2]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,q3,q4,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q4,j2]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
  ·rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,q3,q4,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,q3,q4,q1,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,q3,q4,q0,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,q3,q4,q0,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q4,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q4,q1,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q4,q0,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q4,q0,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q4|⟨q4,q9⟩|q4
   ·linarith only[q3,q4]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,q3,q9,j2]
    ·linarith only[q4,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·linarith only[q4,q6]
    ·linarith only[q4,q1]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,her,hw,q4,q6]
  ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩
   ·linarith only[q3,q4]
   ·linarith only[q3,q9]
   ·linarith only[q3,q4]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,her,hw,q3,q9]
  ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩
   ·linarith only[q3,q4]
   ·linarith only[q3,q9]
   ·linarith only[q3,q4]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,q3,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.pole.1;have t2:=h.pay.pos;have t3:=h.q.he.1;have t5:=h.q.hv.1;have t7:=h.q.hc;have t9:=h.q.hi;have w0:=h.q.hr;have w1:=h.q.ha;have w6:=h.cz;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,hL,q4,q0,q2]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q1,q2,j1]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q1,q2,j1]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q1,q0,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,hL,wax0,q1,q2]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q1,q2,j1]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q1,q2,j1]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q1,q0,q7]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,hL,q4,q5,j0]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q0,j0,j9]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q0,j0,j9]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q0,q5,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,hL,q4,q5,j0]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q0,j0,j9]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q0,j0,j9]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q0,q5,j3]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q1,q0,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q1,q0,j3]
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q0,q2]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q0,j1]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q1,j1]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q1,q0,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q0,q2]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,wax1,q1,j1]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,wax1,q1,j1]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q1,q0,q7]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax1,q4,q5,j0]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax1,q4,q5,j9]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q0,j9]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q0,q5,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax1,q4,q5,j0]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax1,q4,q5,j9]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,wax1,q0,j9]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q0,q5,j3]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q1,q0,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q1,q0,j3]
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q0,q2]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q0,j1]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q0,j1]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q1,q0,q7]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q2⟩
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q5,j0]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q5,j9]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,q4,q0,j9]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,q4,q0,q5,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q2,q5]
       ·linarith only[hg,q2,q5]
       ·linarith only[hg,q2,q5]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q1,q0,j3]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax1,q4,q5,j0]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax1,q4,q5,j9]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q0,j9]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q0,q5,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax1,q4,q5,j0]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax1,q4,q5,j9]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,ie,hs,g0x0,wax1,q4,q1,j9]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,ie,hs,g0x0,q4,q1,q5,j3]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q1,q0,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q1,q0,j3]
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q4,q0,q2]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q4,q0,j1]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q4,q0,j1]
      ·linarith only[t7,t3,t9,w0,w8,w6,t2,o9,un,av,uk,ie,hs,lmu2,g0x0,q4,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q4,q0,q2]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q4,q0,j1]
      ·linarith only[t7,t3,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,q4,q0,j1]
      ·linarith only[t7,t3,t9,w0,w8,w6,t2,o9,un,av,uk,ie,hs,lmu2,g0x0,q4,q7]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q4,q0,q2]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q4,q0,j1]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q4,q0,j1]
      ·linarith only[t7,t3,t9,w0,w8,w6,t2,o9,un,av,uk,ie,hs,lmu,g0x0,q1,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q4,q0,q2]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q4,q0,j1]
      ·linarith only[t7,t3,t9,w8,w9,w6,t2,um,ut,hg,ie,hs,wax0,q4,q0,j1]
      ·linarith only[t7,t3,t9,w0,h.q.hs,w8,w6,t2,o9,ue,ie,hs,g0x0,wax0,q7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·linarith only[t3,t9,t5,w1,w8,w9,w6,t2,o9,av,cm,hs,hL,lmu2,g0x0,y2,q4]
   ·linarith only[t3,t9,w0,w8,w6,t2,o9,uk,ur,cm,ie,hs,lmu2,g0x0,y2,q4]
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
   ·rcases extra with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6,_⟩|⟨q4,q9⟩
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,j6]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
   ·rcases extra with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6,_⟩|⟨q4,q9⟩
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·rcases splitGap53 h.q.hp (by decide) (230) with q1|q1
     ·rcases step53 r (460) with q0|q0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,q9,q1,q0]
     ·rcases h.uCases with q0|⟨q0,q2,q7,j1,f4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,q9,q1,q0]
      ·rcases step53 r (462) with q5|q5
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q1,q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,q9,q0,q2,q5]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
   ·rcases extra with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6,_⟩|⟨q4,q9⟩
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,j8]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
   ·rcases extra with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6,_⟩|⟨q4,q9⟩
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·rcases step53 r (358) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (178) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q0]
     ·rcases h.uCases with q0|⟨q0,q2,q7,j1,f4⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q5|q5
       ·rcases h.vCases with q8|⟨q8,f2,f8,g1,g7,y0⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,j6,q1,q0,q5,q8]
        ·linarith only[h.q.he.2,hg,high.eq,wax0,q5,f2,g1]
       ·rcases step53 w (666) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,j6,q0,q5,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,j6,q0,q8]
      ·rcases step53 k (333) with q5|q5
       ·rcases step53 e (0) with q8|q8
        ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q7,q5,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,j6,q2,q7,q5,q8]
       ·rcases h.fix with q8|⟨q8,f2,f8⟩
        ·linarith only[q2,q8]
        ·rcases h.cash67 with j5|⟨j5,f9⟩
         ·linarith only[q2,j5]
         ·rcases step53 r (360) with f0|f0
          ·linarith only[hg,high.eq,wax0,q7,q5,f0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,j6,q5,f2,f9,f0]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
   ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9,j6,j8,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q4,q1]
     ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases splitGap53 h.q.hp (by decide) (170) with q5|q5
       ·linarith only[h.q.hc,h.q.ha,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q6,q7,q5]
       ·rcases h.uCases with q8|⟨q8,f2,f8,g1,g7⟩
        ·rcases splitGap53 h.modT (by decide) (170) with j5|j5
         ·rcases step53 p (658) with f0|f0
          ·rcases step53 a (1) with f3|f3
           ·linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,q6,q5,j5,f0,f3]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f1|f1
            ·linarith only[ay,f3,f1]
            ·rcases step53 k (426) with f5|f5
             ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q6,j5,f0,f5]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,q6,q7,q8,j5,f0,f5]
          ·rcases step53 k (426) with f3|f3
           ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,q6,q7,q5,q8,j5,f3]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,q6,q7,q5,q8,j5,f3]
         ·rcases step53 k (426) with f0|f0
          ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,q6,q7,q5,q8,f0]
          ·rcases step53 T (686) with f3|f3
           ·rcases splitGap53 h.modT (by decide) (171) with f1|f1
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,q6,q7,q5,q8,f0,f1]
            ·linarith only[un,f3,f1]
           ·rcases splitGap53 h.modT (by decide) (171) with f1|f1
            ·linarith only[q8,f3,f1]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,q7,q5,q8,f0,f1]
        ·rcases splitGap53 h.q.hp (by decide) (171) with j5|j5
         ·linarith only[h.q.hc,h.b0,h.cz,h.pay.floor,um,uv,ie,lm,high.eq,g0x0,wax0,wax1,q6,q7,f8,j5]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,uv,high.eq,high.w5,g0x0,wax0,wax1,q6,q7,q8,j5]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,q4,j8,j2,q0]
      ·rcases step53 p (1679) with q5|q5
       ·rcases h.vCases with q8|⟨q8,f2,f8,g1,g7,y0⟩
        ·linarith only[h.q.hc,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,q4,q9,j8,j2,q0,q5,q8]
        ·linarith only[h.q.hv.2,ie,high.eq,g0x0,wax0,j8,q0,q5,q8,f2]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,q4,q9,j2,q0,q5]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases h.vCases with q0|⟨q0,q2,q7,j1,f4,g6⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,q4,q9,j8,j2,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j6,q0,q2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q4,q9,j8,j2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q4,q9,j8,j2]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9,j6,j8,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q4,q1]
      ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,q6,q2]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,q4,q9,j8,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,q4,q9,j8,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q4,q9,j8,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q4,q9,j8,q6]
    ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9,j6,j8,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q4,q1]
      ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,q6,q2]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,ge8,q4,q9,j8,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,ge8,q4,q9,j8,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q4,q9,j8,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q4,q9,j8,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y2]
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
theorem pay72PriceProofG25663x474taltr5 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,j7,f7,g5⟩|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·rcases h.zeros60 with ⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,un,ez,ezr,q3,j7,f7,q4]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,q3,j7,f7,q4,q1]
    ·rcases step53 e (0) with q0|q0
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,q3,j7,f7,q1,q0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ez,erz,q3,j7,f7,q4,q0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,q3,j7,f7,q4,q9,j6]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,q3,j7,f7,q4,q9,j6]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,q3,j7,f7,q4,q9,j6]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,q3,j7,f7,q4,q9,j6,j8]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,q3,j7,f7,q4,q9,j6,j8]
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,hmin,ez,ezr,hz.hw,q3,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,hmin,ezr,erz,az,hz.hw,q3,q4,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,q3,q4,q1,q6]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q2⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,hmin,ezr,q3,j2,j4,q0]
     ·rcases splitMultiple53 hwke (by decide) (426) with q5|q5
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,erz,q3,q1,q0,q5]
      ·rcases splitMultiple53 h.hd (by decide) (128) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,ez,hz.hw,q3,q1,q0,q5,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with j5|j5
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ay,ez,erz,q3,q1,q0,q8,j5]
        ·rcases step53 a (690) with f0|f0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q1,q0,q8,f0]
         ·rcases splitMultiple53 hwke (by decide) (430) with f3|f3
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q0,q8,f0,f3]
          ·rcases splitGap53 h.q.hp (by decide) (172) with f1|f1
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q0,f0,f3,f1]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.floor,ut,ez,erz,q3,q1,q0,f1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,q3,q1,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,erz,az,q3,q1,j2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,q3,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,hz.hw,q3,q1,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,q3,q4,q1,j4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ez,az,hz.hw,q3,q1,j2,j4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,ez,ezr,q3,q4,q1,j4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,q3,q4,q1,j4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,rb,hmin,ezr,erz,hz.hw,q3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,rb,hmin,ez,ezr,az,hz.hw,q3]
  ·rcases h.cash67 with q4|⟨q4,q9⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,q1]
    ·rcases h.neg hz with q0|⟨q0,q2⟩
     ·rcases h.vCases with q5|⟨q5,j0,j3,j9,g0,g2⟩
      ·rcases h.zeros60 with ⟨q8,f2⟩|⟨q8,f2⟩|⟨q8,f2,f8,g1⟩|⟨q8,f2,f8,g1⟩|⟨q8,f2,f8,g1⟩|⟨q8,f2,f8,g1⟩|⟨q8,f2,f8,g1⟩
       ·linarith only[q4,q8]
       ·rcases step53 k (-1) with j5|j5
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,hmin,q3,q4,q1,j5]
        ·rcases step53 e (0) with f0|f0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,q3,q4,q0,q5,j5,f0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f3|f3
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,hmin,q3,q4,q1,q5,f2,f0,f3]
          ·rcases step53 w (0) with f1|f1
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,q3,q4,q1,q5,f0,f1]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,hmin,ez,q3,q4,f0,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.floor,ut,hmin,ez,q3,q4,f2,f8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,q3,q4,f2,f8,g1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.floor,ut,hmin,ez,q3,q4,f2,f8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,q3,q4,f2,f8,g1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,q3,q4,f2,f8,g1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,q3,q0,q5,j9,g2,ve]
     ·rcases h.vCases with q5|⟨q5,j0,j3,j9,g0,g2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,q3,q4,q1,q0,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,q3,q0,q2,q5,g2,ve]
   ·rcases h.uCases with q1|⟨q1,q6,j2,j4,g3⟩
    ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q0]
     ·rcases h.vCases with q5|⟨q5,j0,j3,j9,g0,g2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,hmin,ez,q3,q4,q1,q0,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       linarith only[q4,g0]
    ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,uv,uk,hmin,ez,q3,q9,q1,j2,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7,f7⟩|⟨q3,j7,f7⟩|⟨q3,j7⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hmin,ie,gr,her,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hmin,ie,gr,her,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hmin,ie,ef,gr,her,hw]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.pole.1;have t2:=h.pay.pos;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t6:=h.q.hv.2;have t7:=h.q.hc;have w6:=h.cz;have w7:=h.bi;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q4|q4
    ·linarith only[t7,t4,t5,h.q.ha,w7,w9,w6,t2,o9,av,hmin,hg,ie,hk,hX,lmu,wax0,q4]
    ·linarith only[t7,t4,t5,w7,w9,w6,t2,um,ut,hmin,hg,ie,hk,hL,hX,wax0,q4]
   ·rcases nu with q4|q4
    ·linarith only[t7,t4,t5,h.q.ha,w7,w9,w6,t2,o9,av,hmin,hg,ie,hk,xmu,wax0,wax1,q4]
    ·linarith only[t7,t4,t5,t6,w7,w9,w6,t2,um,ut,hmin,hg,hk,xmu,wax0,wax1,q4]
   ·rcases nu with q4|q4
    ·linarith only[t7,t4,t5,h.q.ha,w7,w9,w6,t2,o9,av,hmin,hg,ie,hk,lmu,xmu,wax2,q4]
    ·linarith only[t7,t4,t5,w7,w9,w6,t2,um,ut,hmin,hg,ie,hk,lmu,wax0,wax2,q4]
   ·rcases h.vCases with q4|⟨q4,q9,j6,j8,f6,y1⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·rcases step53 w (1) with q0|q0
      ·rcases step53 e (0) with q5|q5
       ·linarith only[t7,h.q.hr,w7,w6,t2,ut,uk,hmin,ie,hs,g0x0,wax0,wax1,q4,q1,q5]
       ·linarith only[t7,w7,w9,w6,t2,re,ut,hmin,hk,g0x0,wax0,wax1,q4,q1,q0,q5]
      ·linarith only[t7,t4,t5,t6,w7,w9,w6,t2,ut,hmin,hk,g0x0,wax0,wax1,q1,q0]
     ·rcases h.uCases with q0|⟨q0,q2,q7,j1,f4⟩
      ·linarith only[t7,t4,t6,w7,w9,w6,t2,re,hmin,hk,g0x0,wax0,wax1,q4,q1,q0]
      ·rcases splitGap53 h.modT (by decide) (1) with q5|q5
       ·linarith only[t7,t4,t6,w7,w6,t2,uk,hmin,hk,g0x0,wax0,wax1,q4,q6,q0,q7,q5]
       ·linarith only[t7,t4,t5,t6,w7,w6,t2,uk,ue,hmin,hk,g0x0,wax0,wax1,q0,q5]
    ·have vr:=hv q4
     linarith only[t7,t4,t6,w7,w6,t2,o9,hmin,hk,hs,g0x0,wax0,wax1,q4,y1,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q4|q4
   ·linarith only[t4,t5,t6,h.q.ha,w7,w9,w6,t2,o9,av,cm,hmin,hk,hX,lmu,xmu,g0x0,q4]
   ·linarith only[t4,w7,w9,w6,t2,re,ut,uk,ue,cm,hmin,ie,hk,lmu,xmu,g0x0,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-101) with q4|q4
    ·rcases splitMultiple53 hkpe (by decide) (334) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,q4,q1]
     ·rcases splitMultiple53 hgap (by decide) (309) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,q1,q0]
      ·rcases splitMultiple53 hkpe (by decide) (335) with q5|q5
       ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,ie,q4,q0,q5]
       ·rcases splitMultiple53 hgre (by decide) (-102) with q8|q8
        ·rcases splitMultiple53 hwke (by decide) (2023) with j5|j5
         ·rcases h.uCases with f0|⟨f0,y3,y4,o0,o1⟩
          ·rcases h.vCases with f3|⟨f3,y5,o2,o3,o4,o5⟩
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q8,j5,f0,f3]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,q0,f0,f3,y5]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,q0,y3,y4]
         ·rcases step53 G (2076) with f0|f0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,high.eq,wax0,wax1,j5,f0]
          ·rcases splitMultiple53 hwke (by decide) (2024) with f3|f3
           ·linarith only[high.eq,g0x0,wax0,q8,f0,f3]
           ·rcases splitGap53 h.q.hp (by decide) (726) with f1|f1
            ·linarith only[hg,high.eq,wax0,q8,f3,f1]
            ·rcases splitMultiple53 hgap (by decide) (312) with f5|f5
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,f1,f5]
             ·rcases splitMultiple53 hgre (by decide) (-103) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d10x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,f5,d10x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q5,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0,wax1,q4]
   ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9,j6,j8,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q4,q1]
     ·rcases splitGap53 h.modT (by decide) (686) with q0|q0
      ·rcases h.uCases with q5|⟨q5,j0,j3,j9,g0⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q6,q0,q5]
       ·rcases step53 r (1366) with q8|q8
        ·linarith only[h.q.hv.1,h.q.hv.2,hmin,hg,ie,lm,j3,q8]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,q6,q0,q8]
      ·rcases splitMultiple53 h4 (by decide) (768) with q5|q5
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,q0,q5]
       ·rcases splitMultiple53 hgap (by decide) (342) with q8|q8
        ·rcases h.uCases with j5|⟨j5,f9,g9,y6,y8⟩
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,q6,q5,q8,j5]
         ·rcases splitMultiple53 hkpe (by decide) (428) with f0|f0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,q0,q5,g9,f0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,q6,q8,f0]
        ·rcases splitMultiple53 hwke (by decide) (2224) with j5|j5
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,q8,j5]
         ·rcases splitMultiple53 hkpe (by decide) (428) with f0|f0
          ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,q8,j5,f0]
          ·rcases splitMultiple53 hgap (by decide) (343) with f3|f3
           ·rcases h.uCases with f1|⟨f1,o6,y9,o7,o8⟩
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,q6,f0,f3,f1]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,q6,q8,y9]
           ·rcases splitMultiple53 hkpe (by decide) (429) with f1|f1
            ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,f3,f1]
            ·rcases splitMultiple53 hgap (by decide) (344) with f5|f5
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,q6,f1,f5,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,q6,f3,d10x2]
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,f5,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,f5,d10x0,d11x0]
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·rcases h.uCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4⟩
                  ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,q6,d11x0,d13x0,d14x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,q6,d11x0,d14x2]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d13x0,d14x0]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d15x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·linarith only[g0x0,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,q6,d17x0,d18x0]
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d19x0,d20x0]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·linarith only[h.q.he.2,hg,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·rcases h.uCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4⟩
                           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,q6,d21x0,d22x0,d23x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,q6,d21x0,d23x2]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,g0x0,wax0,wax1,d18x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,q6,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,q6,d25x0,d26x0]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,d26x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hgap (by decide) (355) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,q6,d28x0,d29x0]
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q6,d29x0]
                   ·rcases h.uCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4⟩
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,q6,d14x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,q6,d13x0,d16x2]
    ·rcases step53 p (6773) with q1|q1
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,wax0,wax1,q4,j6,j8,q1]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q0|q0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,av,ie,lm,g0x0,wax0,wax1,q4,j6,q1,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,q4,j6,j8,q0]
    ·rcases h.vCases with q1|⟨q1,q6,j2,j4,g3,g8⟩
     ·rcases h.highCash64 high with ⟨q0,q2⟩|q0|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩
      ·linarith only[q4,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,q4,q9,j8,q1,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,q4,q9,q1,q2,q7,j1]
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with q8|q8
        ·rcases splitMultiple53 hkpe (by decide) (582) with j5|j5
         ·rcases step53 p (2770) with f0|f0
          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,j5,f0]
          ·rcases step53 k (1768) with f3|f3
           ·rcases splitMultiple53 hkpe (by decide) (580) with f1|f1
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (274) with f5|f5
             ·rcases splitMultiple53 hgap (by decide) (189) with d10x0|d10x0
              ·linarith only[h.q.hi,ay,hmin,wax0,q9,q1,f3,f5,d10x0]
              ·rcases step53 p (2848) with d11x0|d11x0
               ·rcases splitMultiple53 hwke (by decide) (2370) with d12x0|d12x0
                ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d10x0,d11x0,d12x0]
                ·linarith only[high.eq,high.w5,g0x0,wax0,q1,j1,q8,f3,d10x0,d11x0,d12x0]
               ·rcases step53 a (546) with d12x0|d12x0
                ·rcases splitMultiple53 htri (by decide) (454) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (190) with d14x0|d14x0
                  ·linarith only[h.q.hi,hmin,hg,high.eq,q9,q1,d13x0,d14x0]
                  ·rcases step53 p (2874) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2369) with d16x0|d16x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d14x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgre (by decide) (-452) with d17x0|d17x0
                     ·linarith only[high.eq,high.w5,g0x0,wax0,q9,q1,q8,f3,d14x0,d17x0]
                     ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d15x0,d16x0,d17x0]
                   ·rcases splitMultiple53 htri (by decide) (451) with d16x0|d16x0
                    ·rcases splitMultiple53 hrp (by decide) (-192) with d17x0|d17x0
                     ·rcases step53 p (2900) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2368) with d19x0|d19x0
                       ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d17x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hgre (by decide) (-449) with d20x0|d20x0
                        ·linarith only[high.eq,high.w5,g0x0,wax0,q1,j1,q8,f3,d17x0,d18x0,d20x0]
                        ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d18x0,d19x0,d20x0]
                      ·rcases step53 k (1766) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (575) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d20x0]
                        ·linarith only[hmin,high.eq,high.w5,g0x0,wax0,q9,q1,q8,d19x0,d20x0]
                       ·rcases splitMultiple53 hwke (by decide) (2368) with d20x0|d20x0
                        ·rcases splitMultiple53 h4 (by decide) (768) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hg,high.eq,wax1,q4,q1,j1,q5,d17x0,d19x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d20x0,d21x0]
                        ·rcases splitGap53 h.q.hp (by decide) (832) with d21x0|d21x0
                         ·rcases splitMultiple53 h4 (by decide) (768) with d22x0|d22x0
                          ·linarith only[d20x0,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,f3,d20x0,d22x0]
                         ·linarith only[high.w5,g0x0,wax0,q9,q1,q8,f3,d17x0,d21x0]
                     ·linarith only[h.q.hi,hmin,hg,q9,q1,d16x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (128) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.w5,g0x0,wax0,wax1,q4,q1,q5,d15x0,d16x0,d17x0]
                     ·linarith only[ie,high.w5,g0x0,wax0,q9,q8,f3,d16x0,d17x0]
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,q4,q1,j1,q5,d12x0,d13x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,q5,f3,d11x0,d12x0]
             ·rcases step53 p (2822) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,f1,d10x0]
              ·rcases step53 k (1767) with d11x0|d11x0
               ·linarith only[ya,hmin,high.eq,high.w5,g0x0,wax0,q9,q1,q8,f5,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,q4,q1,j1,q5,f1,d11x0,d12x0]
                ·linarith only[ya,ie,high.eq,high.w5,g0x0,wax0,q9,q8,f3,f5,d12x0]
            ·linarith only[hmin,high.eq,high.w5,g0x0,wax0,q9,q1,q8,f3,f1]
           ·rcases splitMultiple53 hwke (by decide) (2373) with f1|f1
            ·rcases splitMultiple53 h4 (by decide) (768) with f5|f5
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,hg,high.eq,wax1,q4,q1,j1,q5,f3,f1,f5]
             ·rcases splitMultiple53 hgre (by decide) (-455) with d10x0|d10x0
              ·linarith only[hg,high.eq,wax0,f1,f5,d10x0]
              ·rcases splitMultiple53 hkpe (by decide) (579) with d11x0|d11x0
               ·rcases splitMultiple53 htri (by decide) (453) with d12x0|d12x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (271) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (191) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,hg,high.eq,wax1,q4,q9,q1,j1,q5,f5,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 htri (by decide) (450) with d15x0|d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (128) with d16x0|d16x0
                    ·linarith only[wax0,f5,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,f1,d16x0]
                   ·rcases splitMultiple53 hkpe (by decide) (578) with d16x0|d16x0
                    ·linarith only[high.eq,g0x0,wax0,f1,d14x0,d15x0,d16x0]
                    ·linarith only[h.q.he.2,hg,high.eq,wax0,f1,d14x0,d16x0]
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·linarith only[wax0,f5,d14x0]
                  ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,wax0,q8,f1,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,f5,d11x0,d12x0]
               ·linarith only[h.q.he.2,hg,high.eq,wax0,f1,d10x0,d11x0]
            ·rcases splitMultiple53 hrp (by decide) (-188) with f5|f5
             ·rcases splitMultiple53 hkpe (by decide) (581) with d10x0|d10x0
              ·rcases splitMultiple53 htri (by decide) (459) with d11x0|d11x0
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[h.q.hi,g0x0,wax0,q9,q1,f1,d11x0,d12x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d10x0,d12x0]
               ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,f1,d10x0,d11x0]
              ·rcases splitMultiple53 htri (by decide) (462) with d11x0|d11x0
               ·rcases splitGap53 h.q.hp (by decide) (837) with d12x0|d12x0
                ·linarith only[h.q.he.2,hg,high.eq,wax0,d10x0,d11x0,d12x0]
                ·rcases step53 p (2840) with d13x0|d13x0
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·linarith only[g0x0,f5,d12x0,d14x0]
                  ·linarith only[high.eq,high.w5,g0x0,wax0,q9,q1,j1,q8,j5,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·linarith only[g0x0,f5,d12x0,d14x0]
                  ·rcases step53 p (2910) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,j5,d14x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,q5,d10x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,j5,d16x0]
               ·linarith only[h.q.hi,high.eq,g0x0,wax0,q9,q1,j5,f5,d11x0]
             ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,j5,f1,f5]
         ·rcases splitMultiple53 hgre (by decide) (-465) with f0|f0
          ·rcases splitMultiple53 hkpe (by decide) (583) with f3|f3
           ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,f0,f3]
           ·rcases splitMultiple53 htri (by decide) (466) with f1|f1
            ·rcases splitMultiple53 hgap (by decide) (187) with f5|f5
             ·linarith only[h.q.he.2,hg,high.eq,wax0,f3,f1,f5]
             ·rcases splitMultiple53 hwke (by decide) (2384) with d10x0|d10x0
              ·linarith only[high.eq,g0x0,wax0,f0,f5,d10x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (279) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,q4,q9,q1,j1,q5,f0,d10x0,d11x0]
               ·linarith only[h.q.he.2,ya,high.eq,high.w5,q8,f1,d11x0]
            ·rcases splitMultiple53 hkpe (by decide) (584) with f5|f5
             ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,f1,f5]
             ·rcases splitMultiple53 hgap (by decide) (187) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,q5,q8,f5,d10x0]
              ·rcases splitMultiple53 hkpe (by decide) (585) with d11x0|d11x0
               ·linarith only[h.q.hi,high.eq,g0x0,wax0,q9,q1,f1,d10x0,d11x0]
               ·rcases splitMultiple53 hgre (by decide) (-467) with d12x0|d12x0
                ·rcases splitMultiple53 hwke (by decide) (2389) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,d10x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (586) with d14x0|d14x0
                  ·linarith only[h.q.hi,high.eq,g0x0,wax0,q9,q1,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,q5,q8,d14x0,d15x0]
                   ·rcases splitMultiple53 hrp (by decide) (-190) with d16x0|d16x0
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (282) with d17x0|d17x0
                     ·rcases splitMultiple53 hgre (by decide) (-470) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,q4,q9,q1,j1,q5,d15x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgap (by decide) (190) with d19x0|d19x0
                       ·linarith only[hg,high.eq,d15x0,d18x0,d19x0]
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (280) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,q4,q9,q1,j1,q5,d12x0,d15x0,d20x0]
                        ·rcases step53 p (2842) with d21x0|d21x0
                         ·rcases splitMultiple53 hwke (by decide) (2409) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d19x0,d21x0,d22x0]
                          ·rcases splitMultiple53 htri (by decide) (468) with d23x0|d23x0
                           ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d21x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hwke (by decide) (2411) with d24x0|d24x0
                            ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d19x0,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (130) with d25x0|d25x0
                             ·linarith only[high.eq,g0x0,wax0,d19x0,d24x0,d25x0]
                             ·linarith only[h.q.he.2,ay,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d17x0,d21x0,d25x0]
                         ·rcases splitMultiple53 h.hd (by decide) (130) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,q5,d12x0,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d18x0,d22x0]
                     ·rcases splitMultiple53 hwke (by decide) (2410) with d18x0|d18x0
                      ·linarith only[h.q.he.2,ya,high.eq,high.w5,g0x0,wax0,q8,d16x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgre (by decide) (-471) with d19x0|d19x0
                       ·rcases splitMultiple53 hwke (by decide) (2412) with d20x0|d20x0
                        ·linarith only[high.eq,g0x0,wax0,d16x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (130) with d21x0|d21x0
                         ·linarith only[g0x0,wax0,d16x0,d20x0,d21x0]
                         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (285) with d22x0|d22x0
                          ·rcases splitMultiple53 hgre (by decide) (-475) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,q4,q9,q1,j1,q5,d21x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (595) with d24x0|d24x0
                            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (283) with d25x0|d25x0
                             ·rcases splitMultiple53 hgap (by decide) (192) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,q4,q9,q1,j1,q5,d21x0,d25x0,d26x0]
                              ·linarith only[h.q.hi,high.eq,g0x0,wax0,q9,q1,d19x0,d24x0,d26x0]
                             ·rcases step53 p (2852) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d21x0,d24x0,d26x0]
                              ·rcases step53 k (1809) with d27x0|d27x0
                               ·linarith only[ya,high.eq,high.w5,g0x0,wax0,q9,q1,q8,d21x0,d25x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (131) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,q4,q1,j1,q5,d24x0,d27x0,d28x0]
                                ·linarith only[h.q.he.1,ya,ie,high.eq,high.w5,g0x0,wax0,q9,d24x0,d25x0,d28x0]
                            ·rcases splitMultiple53 hrp (by decide) (-192) with d25x0|d25x0
                             ·rcases splitMultiple53 htri (by decide) (474) with d26x0|d26x0
                              ·rcases splitGap53 h.q.hp (by decide) (857) with d27x0|d27x0
                               ·linarith only[h.q.he.2,hg,high.eq,wax0,d24x0,d26x0,d27x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d26x0,d27x0]
                              ·rcases splitMultiple53 hkpe (by decide) (596) with d27x0|d27x0
                               ·linarith only[high.eq,g0x0,wax0,d23x0,d25x0,d26x0,d27x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d23x0,d27x0]
                             ·linarith only[hg,high.eq,d21x0,d23x0,d25x0]
                          ·rcases splitMultiple53 h.hd (by decide) (131) with d23x0|d23x0
                           ·rcases splitMultiple53 hgre (by decide) (-476) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d23x0,d24x0]
                            ·linarith only[h.q.he.2,ya,high.eq,high.w5,q8,d22x0,d24x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d23x0]
                       ·linarith only[h.q.he.2,ya,high.eq,high.w5,q8,d17x0,d19x0]
                    ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q9,q1,q5,q8,d15x0,d16x0]
                ·rcases splitMultiple53 hgap (by decide) (188) with d13x0|d13x0
                 ·linarith only[h.q.he.2,hg,high.eq,wax0,d11x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hwke (by decide) (2393) with d14x0|d14x0
                  ·linarith only[h.q.he.2,high.eq,g0x0,wax0,f1,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·linarith only[high.eq,g0x0,wax0,d12x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hkpe (by decide) (589) with d16x0|d16x0
                    ·linarith only[high.eq,g0x0,wax0,f1,d12x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgap (by decide) (191) with d17x0|d17x0
                     ·linarith only[hg,high.eq,d12x0,d15x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (590) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,f1,d12x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgap (by decide) (192) with d19x0|d19x0
                       ·linarith only[h.q.he.2,hg,high.eq,wax0,d12x0,d18x0,d19x0]
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,f1,d19x0]
          ·rcases splitGap53 h.q.hp (by decide) (838) with f3|f3
           ·linarith only[h.q.he.2,hg,high.eq,wax0,j5,f0,f3]
           ·rcases splitMultiple53 hgap (by decide) (187) with f1|f1
            ·linarith only[f0,f3,f1]
            ·rcases splitMultiple53 hwke (by decide) (2379) with f5|f5
             ·linarith only[high.eq,g0x0,wax0,f3,f1,f5]
             ·rcases splitMultiple53 hkpe (by decide) (583) with d10x0|d10x0
              ·rcases step53 p (2814) with d11x0|d11x0
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,f1,f5,d12x0]
                ·linarith only[high.eq,high.w5,g0x0,wax0,q9,q1,j1,q8,d10x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,f1,f5,d12x0]
                ·rcases step53 p (2884) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d10x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,q5,j5,d13x0,d14x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d10x0,d14x0]
              ·rcases step53 p (2788) with d11x0|d11x0
               ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,f0,f1,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,f1,f5,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (189) with d13x0|d13x0
                 ·linarith only[hg,high.eq,f0,d12x0,d13x0]
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (277) with d14x0|d14x0
                  ·rcases splitMultiple53 hgap (by decide) (190) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,q4,q9,q1,j1,q5,d12x0,d14x0,d15x0]
                   ·rcases step53 p (2858) with d16x0|d16x0
                    ·rcases splitMultiple53 hwke (by decide) (2389) with d17x0|d17x0
                     ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hgre (by decide) (-460) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2391) with d19x0|d19x0
                       ·linarith only[high.eq,g0x0,wax0,d15x0,d18x0,d19x0]
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (276) with d20x0|d20x0
                        ·linarith only[ay,high.eq,high.w5,g0x0,wax0,q9,q1,j1,d16x0,d18x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (129) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,d15x0,d19x0,d21x0]
                         ·linarith only[h.q.he.2,ay,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d14x0,d16x0,d21x0]
                      ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d16x0,d17x0,d18x0]
                    ·rcases splitMultiple53 h.hd (by decide) (129) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,q5,d10x0,d16x0,d17x0]
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d14x0,d17x0]
                  ·rcases step53 p (2832) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2390) with d16x0|d16x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d13x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgre (by decide) (-463) with d17x0|d17x0
                     ·rcases splitMultiple53 hwke (by decide) (2392) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,d13x0,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (129) with d19x0|d19x0
                       ·linarith only[high.eq,g0x0,wax0,d13x0,d18x0,d19x0]
                       ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,f0,d15x0,d19x0]
                     ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,d15x0,d16x0,d17x0]
                   ·rcases step53 k (1781) with d16x0|d16x0
                    ·linarith only[ya,high.eq,high.w5,g0x0,wax0,q9,q1,q8,d12x0,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (129) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,q4,q1,j1,q5,d13x0,d16x0,d17x0]
                     ·rcases step53 p (2868) with d18x0|d18x0
                      ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,q1,j1,q8,f0,d17x0,d18x0]
                      ·rcases step53 a (558) with d19x0|d19x0
                       ·rcases splitMultiple53 htri (by decide) (464) with d20x0|d20x0
                        ·rcases splitMultiple53 hgap (by decide) (192) with d21x0|d21x0
                         ·linarith only[h.q.hi,hg,high.eq,q9,q1,d17x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,q4,q1,j1,q5,q8,d14x0,d21x0]
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,q4,q1,j1,q5,d17x0,d19x0,d20x0]
                       ·linarith only[h.q.he.2,high.eq,high.w5,q8,f0,d19x0]
        ·linarith only[h.q.he.2,q9,q1,q8]
       ·linarith only[h.q.he.2,h.bi,q9,q1,q5]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j6,q1,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,q4,q9,j8]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,q4,q9,j8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9,j6,j8,f6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,wax0,q4,j6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,hmin,ie,high.eq,high.w5,g0x0,wax0,q4,q9,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,q4,q9,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,q4,q9,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,hmin,ie,lm,high.eq,high.w2,g0x0,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,ie,la,high.eq,g0x0,g0x1,q4]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,ie,la,high.eq,g0x0,g0x1,q4,q9]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4,g3⟩|⟨q1,q6,j2,j4,g3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,g0x1,q4,q2]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,g0x1,q4,q1,j2,j4]
    ·rcases h.vCases with q0|⟨q0,q2,q7,j1,f4,g6⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,hmin,high.eq,high.w5,g0x0,g0x1,q4,q1,q6,j4,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q0,q2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,q4,q1,q6,j4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,q4,q1,q6,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q4|⟨q4,q9,j6⟩|q4
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,ie,la,high.eq,g0x0,q4]
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,g0x0,q4,q9,j6]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,cm,hmin,ie,lm,high.eq,high.w2,g0x0,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,ie,la,high.eq,high.w2,g0x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x236:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,j7,f7,g5⟩|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·rcases mix with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q3,j7,g5,j8]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q3,j7,g5,j8,f6]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,erz,q3,j7,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.floor,av,ur,erz,q3,j7,q6,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9,g0⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,q3,j7,q4,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,av,ur,erz,q3,j7,q4,q2,j0,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,q6,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,j4,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j7,q1,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j7,q2,q5,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q3,j7,q1,j2,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j7,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,q3,j7,q1,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero66 with q5|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·rcases h.zero67plus with j5|j5|j5|j5|⟨j5,f9⟩|j5|j5|j5
        ·linarith only[q1,j5]
        ·linarith only[q6,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,q3,j7,q1,q2,q8,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,j7,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.limit,ut,ezr,erz,q3,j7,q1,q2,q5,j5,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,j2,j4,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,j5]
       ·rcases h.zero67plus with j5|j5|j5|j5|⟨j5,f9⟩|j5|j5|j5
        ·linarith only[q1,j5]
        ·linarith only[q6,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,q2,q5,f2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,j7,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,q5,j5,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,j2,j4,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,j5]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,j4,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,q8]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ezr,erz,hz.hw,q3,j7,q1,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q3,j7,q2,q5,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,j7,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q3,j7,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,q2,q5,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,h.pay.pole.1,un,ezr,erz,q3,j7,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,q3,j7,q1,j2,j4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,re,ut,ez,erz,q3,j7,q1,j2,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j7,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j7,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,j7,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j7,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j7,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ue,erz,q3,j7,q1,q2,j0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,j7,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j7,q1,q2,q8,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j7,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,q3,j7,q1,j4,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,j7,q1,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j7,q1,q2,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,j7,q1,q2,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j7,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j7,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j7,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j7,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,j7,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ue,erz,q3,j7,q1,q2,j0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,j7,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j7,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,j7,q1,j4,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,j7,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,j7,q1,j4,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,j7,q1,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j7,q1,q2,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,j4,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,erz,q3,j7,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9,g0⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,q3,j7,q4,q2,j0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,q3,j7,q1,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j7,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,q3,j7,q1,j2,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q4]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,ur,erz,q3,j7,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9,g0⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,q3,j7,q4,q2,j0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,q3,j7,q1,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j7,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,re,ut,erz,q3,j7,q1,j2,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1,f4⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j7,q4,j4,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases mix with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[q3,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j7,j6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j7,q9,j6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,j7,q4,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7,f7⟩|⟨q3,j7,f7⟩|⟨q3,j7⟩
  ·rcases hf with q4|q4
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,j7,q4,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q3,j7,q4,j2]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q3,j7,q4,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,j7,q4,j2]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
  ·rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q3,j7,q4,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q3,j7,q4,q1,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q3,j7,q4,q0,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q3,j7,q4,q0,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,j7,q4,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j7,q4,q1,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j7,q4,q0,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j3⟩|⟨q5,j0,j3⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j7,q4,q0,q2,j3]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q4|⟨q4,q9⟩|q4
   ·linarith only[q3,q4]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,gr,her,f7,q4,q9,j2]
    ·linarith only[q4,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·linarith only[q4,q6]
    ·linarith only[q4,q1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,f7,q4,q6]
  ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩
   ·linarith only[q3,q4]
   ·linarith only[q3,q9]
   ·linarith only[q3,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q3,f7,q9]
  ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩
   ·linarith only[q3,q4]
   ·linarith only[q3,q9]
   ·linarith only[q3,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q3,j7,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.pole.1;have t2:=h.pay.pos;have t4:=h.q.he.2;have t5:=h.q.hv.1;have t7:=h.q.hc;have t9:=h.q.hi;have w1:=h.q.ha;have w6:=h.cz;have w8:=h.b0;have w9:=h.so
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
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,hL,wax1,q4,q0,q2]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q1,q2,j1]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q1,q2,j1]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q1,q0,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,hL,wax0,wax1,q1,q2]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,q1,q2,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,q1,q2,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,q1,q0,q7]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,hL,wax1,q4,q5,j0]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q0,j0,j9]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q0,j0,j9]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q0,q5,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,hL,wax1,q4,q5,j0]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,q0,j0,j9]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,q0,j0,j9]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,q0,q5,j3]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,q1,q0,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,q1,q0,j3]
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q0,q2]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q0,j1]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,wax3,q1,j1]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax3,q1,q0,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q0,q2]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,wax3,q1,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,wax3,q1,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax3,q1,q0,q7]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax1,wax3,q4,q5,j0]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax1,wax3,q4,q5,j9]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,wax3,q0,j9]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax3,q0,q5,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax1,wax3,q4,q5,j0]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax1,wax3,q4,q5,j9]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax1,wax3,q0,j9]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax3,q0,q5,j3]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax3,q1,q0,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax3,q1,q0,j3]
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q0,q2]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q0,j1]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q0,j1]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax3,q1,q0,q7]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q2⟩
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q5,j0]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q5,j9]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax1,wax3,q4,q0,j9]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax3,q4,q0,q5,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q2,q5]
       ·linarith only[hg,q2,q5]
       ·linarith only[hg,q2,q5]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax3,q1,q0,j3]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax1,wax3,q4,q5,j0]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax1,wax3,q4,q5,j9]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax1,wax3,q0,j9]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax3,q0,q5,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax1,wax3,q4,q5,j0]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax1,wax3,q4,q5,j9]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hs,g0x0,wax1,wax3,q4,q1,j9]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hs,g0x0,wax3,q4,q1,q5,j3]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax3,q1,q0,j3]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3,j9⟩|⟨q5,j0,j3⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax3,q1,q0,j3]
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax2,q4,q0,q2]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax2,q4,q0,j1]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax2,q4,q0,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,av,ue,hs,rv,lmu2,g0x0,wax2,q4,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax2,q4,q0,q2]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax2,q4,q0,j1]
      ·linarith only[t7,t4,t9,t5,w1,w8,w9,w6,t2,o9,av,hg,hs,wax0,wax2,q4,q0,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,av,ue,hs,rv,lmu2,g0x0,wax2,q4,q7]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax2,q4,q0,q2]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax2,q4,q0,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax2,q4,q0,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,av,ue,hs,rv,lmu,g0x0,wax2,q1,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax2,q4,q0,q2]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax2,q4,q0,j1]
      ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,un,uv,hg,hs,wax0,wax2,q4,q0,j1]
      ·rcases h.vCases with q5|⟨q5,j0,j3,j9,g0,g2⟩
       ·rcases step53 w (0) with q8|q8
        ·linarith only[t7,t9,w6,t2,o9,re,uk,ue,hk,g0x0,wax0,wax2,q7,q5,q8]
        ·rcases h.uCases with j5|⟨j5,f9,g9,y6,y8⟩
         ·linarith only[t7,t4,t5,w8,w9,w6,t2,o9,re,hs,g0x0,wax0,wax2,q7,q8,j5]
         ·linarith only[t7,t4,t9,w6,t2,uk,ur,hk,g0x0,wax0,wax2,q7,q5,j5,f9]
       ·have vr:=hv q5
        rcases nearDiv53 nuq2 with q8|⟨q8,f2⟩
        ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,hs,g0x0,wax0,wax2,q4,q7,q5,g2,q8]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j5|j5
         ·linarith only[t4,vr,j5]
         ·linarith only[t7,t4,t9,w8,w9,w6,t2,o9,hs,g0x0,wax0,wax2,q7,q5,g2,j5]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q1|q1
    ·linarith only[t4,t9,t5,w1,w8,w9,w6,t2,o9,av,cm,hs,hL,lmu2,g0x0,y2,y,q4,q1]
    ·linarith only[t4,t9,t5,w1,w8,w9,w6,t2,o9,av,cm,hs,lmu2,lmu,g0x0,y2,y,q4,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[t4,t9,h.q.hv.2,w8,w9,w6,t2,o9,ut,av,cm,hs,lmu,g0x0,y2,y,q4,q1,q0]
     ·linarith only[t4,t9,h.q.hv.2,w8,w9,w6,t2,o9,uv,cm,hs,lmu2,g0x0,y2,y,q4,q1,q0]
    ·rcases nu with q0|q0
     ·linarith only[t4,t9,w8,w9,w6,t2,o9,un,av,ue,cm,hs,rv,lmu,g0x0,y2,y,q6,q0]
     ·linarith only[t4,t9,w8,w9,w6,t2,ut,uv,ue,cm,hs,rv,g0x0,y2,y,q1,q6,q0]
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
   ·rcases extra with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6,_⟩|⟨q4,q9⟩
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j6]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
   ·rcases extra with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6,_⟩|⟨q4,q9⟩
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·rcases step53 r (230) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (114) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q0]
     ·rcases h.uCases with q0|⟨q0,q2,q7,j1,f4⟩
      ·rcases h.vCases with q5|⟨q5,j0,j3,j9,g0,g2⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q9,q1,q0,q5]
       ·rcases splitGap53 h.q.hp (by decide) (115) with q8|q8
        ·linarith only[h.q.he.2,hg,high.eq,wax0,j0,j9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,q9,q0,q5,j0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q9,q2,q7]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
   ·rcases extra with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6,_⟩|⟨q4,q9⟩
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3,j8]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
   ·rcases extra with ⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6⟩|⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6⟩|⟨q4,q9,j6,_⟩|⟨q4,q9⟩
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
    ·rcases step53 r (179) with q1|q1
     ·rcases step53 i (0) with q0|q0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1,q0]
      ·rcases step53 r (178) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q5]
       ·rcases h.uCases with q8|⟨q8,f2,f8,g1,g7⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
         ·rcases step53 k (165) with f0|f0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q5,f0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax2,q4,j6,q0,q5,q8,f0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,q1,j5]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q1,f8]
     ·rcases h.vCases with q0|⟨q0,q2,q7,j1,f4,g6⟩
      ·rcases h.uCases with q5|⟨q5,j0,j3,j9,g0⟩
       ·rcases h.highCash64 high with ⟨q8,f2⟩|q8|⟨q8,f2,f8,g1⟩|⟨q8,f2,f8,g1⟩
        ·rcases splitGap53 h.q.hp (by decide) (89) with j5|j5
         ·linarith only[h.q.he.2,q1,j5]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax2,j6,q0,q5,q8,j5]
        ·rcases splitGap53 h.q.hp (by decide) (89) with j5|j5
         ·linarith only[h.q.he.2,q1,j5]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,j6,q0,q5,q8,j5]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
         ·linarith only[ay,f2,j5]
         ·rcases step53 r (180) with f0|f0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,wax0,wax2,j6,q5,j5,f0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,j6,q0,q5,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax2,j6,q5,f8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,j6,q0,j0,j3]
      ·rcases step53 r (180) with q5|q5
       ·linarith only[hg,high.eq,wax0,q2,j1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,j6,q0,q2,g6,q5]
    ·linarith only[wax0,q4]
    ·linarith only[wax0,q4]
   ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9,j6,j8,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q4,q1]
     ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q7]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
      ·rcases h.vCases with q5|⟨q5,j0,j3,j9,g0,g2⟩
       ·rcases step53 a (0) with q8|q8
        ·rcases step53 k (213) with j5|j5
         ·rcases step53 r (170) with f0|f0
          ·linarith only[h.q.ha,hg,high.eq,q9,q0,f0]
          ·linarith only[high.eq,g0x0,wax0,q8,j5,f0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q4,j8,j2,q5,j5]
        ·rcases step53 p (798) with j5|j5
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q4,q9,j8,j2,j5]
         ·rcases step53 i (0) with f0|f0
          ·linarith only[h.q.hc,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q4,q9,j6,j8,j2,q5,q8,f0]
          ·linarith only[h.q.hc,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q4,q9,j2,q0,q5,j5,f0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j8,j2,q5,j0,g2]
     ·linarith only[wax0,q1]
    ·rcases h.vCases with q1|⟨q1,q6,j2,j4,g3,g8⟩
     ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases step53 i (0) with q5|q5
       ·rcases step53 k (213) with q8|q8
        ·linarith only[lm,high.eq,g0x0,wax0,q9,q1,q5,q8]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q4,j8,q1,q7,q8]
       ·linarith only[h.q.he.2,q9,q1,q5]
      ·linarith only[wax0,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j6,q1,q6]
    ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q9,j8,j2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q9,j8,j2]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9,j6,j8,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q4,q1]
      ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q2]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q4,j6,j8,q6]
     ·rcases h.vCases with q1|⟨q1,q6,j2,j4,g3,g8⟩
      ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q4,q9,j8,q1,q2]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j6,q1,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,q9,j8,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,q9,j8,q6]
    ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8⟩|⟨q4,q9,j6,j8,f6⟩|⟨q4,q9,j6,j8,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q4,q1]
      ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q2]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q4,j6,j8,q6]
     ·rcases h.vCases with q1|⟨q1,q6,j2,j4,g3,g8⟩
      ·rcases extra with ⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j1⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q4,q9,j8,q1,q2]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j6,q1,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q4,q9,j8,q6]
     ·rcases extra with ⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q4,q9,j8,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q4|⟨q4,q9⟩|q4
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q4]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q4,q9]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4⟩|⟨q1,q6,j2,j4,g3⟩|⟨q1,q6,j2,j4,g3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q4,q2]
    ·rcases step53 p (373) with q0|q0
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q4,q1,q6,j2,j4,q0]
     ·rcases h.vCases with q5|⟨q5,j0,j3,j9,g0,g2⟩
      ·rcases step53 i (0) with q8|q8
       ·linarith only[h.q.hL,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q4,q1,j2,j4,q5,q8]
       ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q4,q1,q6,q0,q5,q8]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,q4,j4,q5,j0,g2]
    ·rcases h.vCases with q0|⟨q0,q2,q7,j1,f4,g6⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q4,q1,q6,j4,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q0,q2]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q4,q1,q6,j4]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q4,q1,q6,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q4|⟨q4,q9,j6⟩|q4
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q4]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q4,q9]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
