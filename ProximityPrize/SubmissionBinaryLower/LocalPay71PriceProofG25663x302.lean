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
theorem pay71PriceProofG25663x181:MixRules62 .psi 1024 ⟨28550210993,25272818561,-29999997000,5188437758,19191057578,-24379479336,-4150579741,0,519705433,5000,575060042,858679538,-10359758275,100,1033473666,0,0⟩ 1037644935:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,j5,g0,g4⟩|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
  ·rcases mix with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j5,j9]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j5,j9,f6]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases splitGap53 h.modT (by decide) (514) with q4|q4
      ·rcases step53 b (0) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,ezr,erz,q3,q6,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ezr,erz,az,hz.hw,q3,q6,q2,q4,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,hz.hw,q3,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,ez,ezr,erz,az,hz.hw,q3,q6,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8,f7⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,q3,q5,q2,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,ez,ezr,erz,az,hz.hw,q3,q5,q2,q9,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,q6,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j0,j3,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q2,q4,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j0,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q3,q1,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f3⟩|j6|j6|j6
        ·linarith only[q1,j6]
        ·linarith only[q6,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q1,j3,q2,q8,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q2,q4,j6,f3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
       ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f3⟩|j6|j6|j6
        ·linarith only[q1,j6]
        ·linarith only[q6,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q1,j3,q2,q4,f1,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q4,j6,f3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q4,q8]
       ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f3⟩|j6|j6|j6
        ·linarith only[q1,j6]
        ·linarith only[q6,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q1,j3,q2,q4,q8,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q4,j6,f3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
       ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f3⟩|j6|j6|j6
        ·linarith only[q1,j6]
        ·linarith only[q6,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q1,j3,q2,q4,q8,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q4,f3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,j3,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,q3,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q1,j0,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,ut,ez,ezr,erz,q3,q1,j0,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q1,q2,q4,q9,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q1,j3,q2,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q1,j3,q2,q9,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q1,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,q2,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,q3,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8,f7⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,q3,q5,q2,q9]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q1,j0,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,q3,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8,f7⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,q3,q5,q2,q9]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q1,j0,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases mix with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j1,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5,g0⟩|⟨q3,j5,g0⟩|⟨q3,j5⟩
  ·rcases hf with q5|q5
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩
    ·linarith only[hw,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,uk,cm,hg,q5,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q3,q5,j0]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,j0]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
  ·rcases hf with q5|q5
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q3,q5,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,q3,q5,q1,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,q3,q5,q0,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,q3,q5,q0,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q5,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q1,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q0,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q5,q0,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
  ·rcases id hp with q5|⟨q5,j1⟩|q5
   ·linarith only[q3,q5]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,q5,j1,j0]
    ·linarith only[q5,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[q5,q6]
    ·linarith only[q5,q1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q5,q6]
  ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,j1]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,j1]
  ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,j1]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have o0:=h.pay.pos;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o7:=h.q.hi;have o9:=h.q.ha;have t2:=h.cz;have t3:=h.bi;have t5:=h.so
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
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,hL,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q1,q2,j4]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q1,q2,j4]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q1,q0,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,hL,wax0,q1,q2]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q1,q2,j4]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q1,q2,j4]
      ·linarith only[o5,o2,o7,o4,t3,t5,t2,o0,ut,uv,hg,hs,wax0,q1,q0,q7]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,hL,q5,q4,q9]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q0,q9,j8]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q0,q9,j8]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q0,q4,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,hL,q5,q4,q9]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q0,q9,j8]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q0,q9,j8]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q0,q4,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q1,q0,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q1,q0,j2]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,wax1,q1,j4]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q1,q0,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q0,q2]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,wax1,q1,j4]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,wax1,q1,j4]
      ·linarith only[o5,o2,o7,o4,t3,t5,t2,o0,ut,uv,hg,hs,wax0,q1,q0,q7]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax1,q5,q4,q9]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax1,q5,q4,j8]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,wax1,q0,j8]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q0,q4,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax1,q5,q4,q9]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax1,q5,q4,j8]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,wax1,q0,j8]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q0,q4,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q1,q0,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q1,q0,j2]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q1,q0,q7]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q2⟩
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q4,q9]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q4,j8]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax1,q5,q0,j8]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,q5,q0,q4,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q2,q4]
       ·linarith only[hg,q2,q4]
       ·linarith only[hg,q2,q4]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q1,q0,j2]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax1,q5,q4,q9]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax1,q5,q4,j8]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,wax1,q0,j8]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q0,q4,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax1,q5,q4,q9]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax1,q5,q4,j8]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,ie,hs,g0x0,wax1,q5,q1,j8]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,ie,hs,g0x0,q5,q1,q4,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q1,q0,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q1,q0,j2]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q5,q0,j4]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,y6,un,av,ue,hs,rv,lmu2,g0x0,q5,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t3,t5,t2,o0,y6,av,hg,hs,wax0,q5,q0,j4]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,y6,un,av,ue,hs,rv,lmu2,g0x0,q5,q7]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o4,t3,t5,t2,o0,ut,uv,hg,hs,wax0,q5,q0,q2]
      ·linarith only[o5,o2,o7,o4,t3,t5,t2,o0,ut,uv,hg,hs,wax0,q5,q0,j4]
      ·linarith only[o5,o2,o7,o4,t3,t5,t2,o0,ut,uv,hg,hs,wax0,q5,q0,j4]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,y6,un,av,ue,hs,rv,lmu,g0x0,q1,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q5,q0,q2]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q5,q0,j4]
      ·linarith only[o5,o2,o7,t3,t5,t2,o0,ut,uv,hg,ie,hs,wax0,q5,q0,j4]
      ·rcases h.vCases with q4|⟨q4,q9,j2,j8,f7,f8⟩
       ·rcases step53 w (0) with q8|q8
        ·linarith only[o5,o7,t3,t2,o0,y6,re,uk,ue,hk,g0x0,wax0,q7,q4,q8]
        ·rcases h.uCases with j6|⟨j6,f3,f9,g2,y1⟩
         ·linarith only[o5,o2,o3,t5,t2,o0,y6,re,hk,hs,g0x0,wax0,q7,q8,j6]
         ·linarith only[o5,o2,o7,t3,t2,o0,uk,ur,hk,g0x0,wax0,q7,q4,j6,f3]
       ·have vr:=hv q4
        rcases nearDiv53 nuq2 with q8|⟨q8,f1⟩
        ·linarith only[o5,o2,o7,t3,t5,t2,o0,y6,hs,g0x0,wax0,q5,q7,q4,f8,q8]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j6|j6
         ·linarith only[o2,vr,j6]
         ·linarith only[o5,o2,o7,t3,t5,t2,o0,y6,hs,g0x0,wax0,q7,q4,f8,j6]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q5|q5
   ·linarith only[o2,o7,o3,o9,t3,t5,t2,o0,y6,av,cm,hs,hL,lmu2,g0x0,y2,q5]
   ·linarith only[o2,o7,t3,t5,t2,o0,ut,uv,ue,cm,hs,rv,lmu2,g0x0,y2,q5]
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
   ·rcases extra with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,j7]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases h.uCases with q1|⟨q1,q6,j0,j3,g5⟩
     ·rcases splitGap53 h.q.hp (by decide) (460) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,j1,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,j1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,j1,q6,j0]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,j9]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases h.uCases with q1|⟨q1,q6,j0,j3,g5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,j7,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,j7,q6,j0]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1,j7,j9,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q5,q1]
     ·rcases extra with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases h.vCases with q4|⟨q4,q9,j2,j8,f7,f8⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with q8|q8
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q8]
        ·rcases h.uCases with j6|⟨j6,f3,f9,g2,y1⟩
         ·rcases step53 T (1379) with f2|f2
          ·rcases splitGap53 h.modT (by decide) (344) with f4|f4
           ·rcases step53 p (1310) with g1|g1
            ·rcases step53 b (0) with f5|f5
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.q.he.1,h.pay.floor,lm,high.eq,high.w5,g0x0,wax0,g1,d10x0]
              ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,q6,q7,q4,q8,j6,f4,f5,d10x0]
             ·rcases step53 p (1307) with d10x0|d10x0
              ·rcases step53 a (1) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.bi,un,ie,high.eq,g0x0,wax0,q6,q8,f4,f5,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,q6,q7,q4,j6,f4,f5,d11x0]
              ·rcases step53 k (852) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax0,wax1,q6,q7,q4,j6,f4,g1,f5,d11x0]
            ·rcases step53 b (0) with f5|f5
             ·rcases splitGap53 h.modT (by decide) (342) with d10x0|d10x0
              ·rcases step53 k (853) with d11x0|d11x0
               ·linarith only[h.q.hc,h.cz,lm,high.eq,high.w2,g0x0,wax0,wax1,q6,q7,q4,q8,j6,f5,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,high.eq,g0x0,wax0,wax1,q6,q7,q4,q8,j6,f5,d10x0,d11x0]
              ·rcases step53 k (853) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.q.he.1,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                ·linarith only[h.q.hc,h.q.he.2,h.cz,lm,high.eq,g0x0,wax0,wax1,q6,q7,q4,q8,j6,g1,f5,d12x0]
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,q6,q7,q4,j6,f5,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,q6,q7,q4,q8,j6,g1,f5]
           ·linarith only[un,f2,f4]
          ·rcases step53 k (852) with f4|f4
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,f4]
           ·rcases step53 p (1307) with g1|g1
            ·rcases step53 b (0) with f5|f5
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.q.he.1,h.pay.floor,high.eq,high.w5,g0x0,wax0,f4,g1,d10x0]
              ·linarith only[h.q.hc,h.q.he.2,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,q6,q7,q4,q8,j6,f4,f5,d10x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,q6,q7,q4,q8,j6,f4,f5]
            ·rcases step53 b (0) with f5|f5
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,q7,q4,q8,j6,f2,f5,d10x0]
              ·linarith only[h.q.hc,h.q.he.2,h.cz,high.eq,g0x0,wax0,wax1,q6,q7,q4,q8,j6,f4,g1,f5,d10x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax0,wax1,q6,q7,q4,q8,j6,f4,g1,f5]
         ·rcases splitGap53 h.q.hp (by decide) (341) with f2|f2
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,f9,f2]
          ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,high.w5,g0x0,wax0,wax1,q6,q7,q4,f2]
       ·linarith only[q5,f7]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
      ·rcases h.vCases with q4|⟨q4,q9,j2,j8,f7,f8⟩
       ·rcases step53 a (0) with q8|q8
        ·linarith only[h.q.hc,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,q5,j7,j9,j0,q0,q4,q8]
        ·rcases step53 p (3358) with j6|j6
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,q5,j1,j9,j0,j6]
         ·rcases step53 k (853) with f2|f2
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,q5,j1,j7,j0,q4,q8,j6,f2]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,q5,j7,j9,j0,q4,q8,f2]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,j9,j0,q4,q9,f8]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases h.vCases with q0|⟨q0,q2,q7,j4,f0,g8⟩
      ·rcases step53 b (0) with q4|q4
       ·rcases step53 i (0) with q8|q8
        ·rcases step53 k (853) with j6|j6
         ·linarith only[lm,high.eq,g0x0,wax0,j1,q0,q8,j6]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,q5,j9,j0,q0,q4,j6]
        ·linarith only[h.q.he.2,j1,q0,q8]
       ·linarith only[h.q.he.2,h.bi,j1,q0,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j7,q0,q2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q5,j1,j9,j0]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q5,j1,j9,j0]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1,j7,j9,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,q6,q2]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,q5,j7,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w2,high.w5,g0x0,wax0,q5,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q5,j1,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q5,j1,j9,q6]
    ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1,j7,j9,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,ge8,q6,q2]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,ge8,q5,j7,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w2,high.w5,g0x0,ge8,q5,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q5,j1,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q5,j1,j9,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,q5]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,q5,j1]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3,g5⟩|⟨q1,q6,j0,j3,g5⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases h.vCases with q4|⟨q4,q9,j2,j8,f7,f8⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y2,q5,q2,q4]
      ·linarith only[q1,f7]
    ·rcases step53 p (1653) with q0|q0
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y2,q5,q1,q6,j0,j3,q0]
     ·rcases h.vCases with q4|⟨q4,q9,j2,j8,f7,f8⟩
      ·rcases step53 k (1450) with q8|q8
       ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,g0x0,g0x1,y2,q5,q1,j0,q0,q4,q8]
       ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y2,q5,q1,j0,j3,q4,q8]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y2,q5,j3,q4,q9,f8]
    ·rcases h.vCases with q0|⟨q0,q2,q7,j4,f0,g8⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y2,q5,q1,q6,j3,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j0,q0,q2]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q5,q1,q6,j3]
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q5,q1,q6,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q5|⟨q5,j1,j7⟩|q5
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,q5]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y2,q5,j1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y2,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x302:MixRules62 .aux 512 ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ 373305664:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,j5,g0,g4⟩|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
  ·rcases mix with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j5,g0,g4,j9]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j5,g0,g4,j9,f6]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,ezr,erz,az,q3,j5,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.floor,ezr,erz,az,q3,j5,q6,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8,f7⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,az,q3,j5,q5,q2,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ezr,erz,az,q3,j5,q5,q2,q9,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,q6,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,j5,j0,j3,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,j5,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,j5,q1,j0,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,q3,j5,q1,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·rcases h.zero67 with j6|j6|j6|⟨j6,f3⟩|j6|j6|j6
        ·linarith only[q1,j6]
        ·linarith only[q6,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,erz,hz.hw,q3,j5,q1,j3,q2,q8,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,ezr,erz,q3,j5,q1,j3,q2,q4,q8,f3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,ezr,erz,q3,j5,q1,j3,q2,q4,q8,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,ezr,erz,q3,j5,q1,j3,q2,q4,q8,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,ezr,erz,q3,j5,q1,j3,q2,q4,q8,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j5,q1,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,j5,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j5,q1,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q3,j5,j3,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,j5,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q3,j5,q1,j0,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,ut,ez,erz,q3,j5,q1,j0,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,q3,j5,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,ezr,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,j5,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,q3,j5,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,j5,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,q3,j5,j3,q2,q9,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,ezr,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,q3,j5,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,q3,j5,j3,q2,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,re,ut,ezr,erz,q3,j5,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,q3,j5,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,re,ut,ezr,erz,q3,j5,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,ezr,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,q3,j5,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,q9⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,q3,j5,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,ezr,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,j5,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,q3,j5,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,q3,j5,j3,q2,q9,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,ezr,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,q3,j5,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,q3,j5,j3,q2,q4]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,q3,j5,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,q3,j5,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j5,q1,q2,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f1⟩|q8|q8|q8
       ·linarith only[q1,q8]
       ·linarith only[q6,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,q3,j5,q1,j3,q2,q4,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j5,q2,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,j5,q1,j3,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j5,q1,q2,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,j5,q1,q2,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,j3,q2,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,ezr,erz,az,q3,j5,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8,f7⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,az,q3,j5,q5,q2,q9]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,j5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q3,j5,q1,j0,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,ezr,erz,az,q3,j5,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8,f7⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,az,q3,j5,q5,q2,q9]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,j5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,j5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q3,j5,q1,j0,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4,f0⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j5,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases mix with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·rcases h.fix with q1|⟨q1,q6,j0⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q3,q0]
     ·rcases h.neg hz with q4|⟨q4,q9⟩
      ·rcases h.vCases with q8|⟨q8,f1,g9,g6,y0,g3⟩
       ·rcases h.zeros60 with ⟨j6,f3⟩|⟨j6,f3⟩|⟨j6,f3,f9,g2⟩|⟨j6,f3,f9,g2⟩|⟨j6,f3,f9,g2⟩|⟨j6,f3,f9,g2⟩|⟨j6,f3,f9,g2⟩
        ·linarith only[q1,j6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f2|f2
         ·rcases step53 r (128) with f4|f4
          ·linarith only[h.q.hc,h.q.hL,h.q.hK,h.cz,h.pay.pos,ut,q3,j5,j1,j7,q1,q0,q4,q8,f4]
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,ay,ez,j5,q5,j1,j7,q1,q8,f3,f2,f4]
         ·rcases step53 w (0) with f4|f4
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,j5,q5,j1,j7,q1,q0,q8,f4]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,q3,j5,j1,j7,q1,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.floor,ut,ez,q3,j5,j1,j7,q1,f3,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,ut,ez,q3,j5,j1,j7,q1,q8,f3,f9,g2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.floor,ut,ez,q3,j5,j1,j7,q1,f3,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,ut,ez,q3,j5,j1,j7,q1,q8,f3,f9,g2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,ez,q3,j5,j1,j7,q1,f3,f9,g2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,q3,j5,j1,j7,q4,q8,g6,g3,ve]
      ·rcases h.vCases with q8|⟨q8,f1,g9,g6,y0,g3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,kwz,j5,q5,j1,j7,q1,q0,q4,q8]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,q3,j5,j1,j7,q9,q8,g3,ve]
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases h.uCases with q4|⟨q4,q9,j2,j8,f7⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q8|q8
       ·linarith only[h.q.hv.1,ez,kwz,q3,q8]
       ·rcases splitGap53 h.modT (by decide) (0) with j6|j6
        ·linarith only[q1,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,j5,q5,j1,j7,q6,q4,q8,j6]
      ·rcases splitGap53 h.q.hp (by decide) (63) with q8|q8
       ·linarith only[h.q.hv.1,ez,kwz,q3,q8]
       ·rcases step53 T (10) with j6|j6
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,uk,q3,j5,j1,j7,q6,q2,q4,j2,q8,j6]
        ·rcases splitGap53 h.modT (by decide) (2) with f2|f2
         ·linarith only[um,j6,f2]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,uk,j5,q5,j1,j7,q6,q8,f2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,um,ut,uv,uk,ez,kwz,q3,j5,j1,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,j5,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5,g0⟩|⟨q3,j5,g0⟩|⟨q3,j5⟩
  ·rcases hf with q5|q5
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,j5,q5,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,j5,q5,q1,j0]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q3,j5,q5,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q3,j5,q5,j0]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
  ·rcases hf with q5|q5
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,q3,j5,q5,q1,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,q3,j5,q5,q1,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,q3,j5,q5,q0,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,q3,j5,q5,q0,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,j5,q5,q1,q7]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j5,q5,q1,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j5,q5,q0,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,q9⟩|⟨q4,q9,j2⟩|⟨q4,q9,j2⟩|⟨q4,q9⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j5,q5,q0,q2,j2]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
  ·rcases id hp with q5|⟨q5,j1⟩|q5
   ·linarith only[q3,q5]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·linarith only[q3,q6]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,q3,g0,j1,j0]
    ·linarith only[q5,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[q5,q6]
    ·linarith only[q5,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,g0,q5,q6]
  ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,j1]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,g0,j1]
  ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,j1]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,j5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pole.1;have o0:=h.pay.pos;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o7:=h.q.hi;have o9:=h.q.ha;have t2:=h.cz;have t4:=h.b0;have t5:=h.so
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
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,hL,hX,wax1,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,q1,q2,q7,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,q1,q2,q7,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hs,wax0,wax1,q1,q0,q2,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,hL,hX,wax0,wax1,q1,q2]
      ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,q1,q2,q7,j4]
      ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,q1,q2,q7,j4]
      ·linarith only[o5,o2,t4,t5,t2,o0,y6,ut,uv,hg,ie,hk,wax0,wax1,q1,q0,q2,q7]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,hL,hX,wax1,q5,q4,q9]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,q0,q9,j2,j8]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,q0,q9,j2,j8]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,q0,q4,q9,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,hL,hX,wax1,q5,q4,q9]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,q0,q9,j2,j8]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,q0,q9,j2,j8]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,q0,q4,q9,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,q1,q0,q9,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,q1,q0,q9,j2]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax1,wax2,wax3,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax1,wax2,wax3,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,wax3,q1,q7,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hs,wax0,wax3,q1,q0,q2,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax1,wax2,wax3,q5,q0,q2]
      ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q1,j4]
      ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,wax3,q1,q7,j4]
      ·linarith only[o5,o2,t4,t5,t2,o0,y6,ut,uv,hg,ie,hk,wax0,wax3,q1,q0,q2,q7]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax1,wax2,wax3,q5,q4,q9]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax1,wax2,wax3,q5,q4,j8]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,wax3,q0,j2,j8]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax3,q0,q4,q9,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax1,wax2,wax3,q5,q4,q9]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax1,wax2,wax3,q5,q4,j8]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,wax3,q0,j2,j8]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax3,q0,q4,q9,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax3,q1,q0,q9,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax3,q1,q0,q9,j2]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax1,wax2,wax3,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax1,wax2,wax3,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax1,wax2,wax3,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hs,wax0,wax3,q1,q0,q2,q7]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q2⟩
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax1,wax2,wax3,q5,q4,q9]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax1,wax2,wax3,q5,q4,j8]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hk,g0x0,wax1,wax2,wax3,q5,q0,j8]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hk,g0x0,wax3,q5,q0,q4,q9,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q2,q4]
       ·linarith only[hg,q2,q4]
       ·linarith only[hg,q2,q4]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax3,q1,q0,q9,j2]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax1,wax2,wax3,q5,q4,q9]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax1,wax2,wax3,q5,q4,j8]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,wax2,wax3,q0,j8]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax3,q0,q4,q9,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax1,wax2,wax3,q5,q4,q9]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax1,wax2,wax3,q5,q4,j8]
       ·rcases splitGap53 h.q.hp (by decide) (127) with q8|q8
        ·linarith only[o5,o2,o4,t4,t5,t2,o0,ut,uv,hk,g0x0,wax1,wax2,wax3,q5,q1,j8,q8]
        ·linarith only[o5,o2,o7,t4,t5,t2,o0,y6,ut,uv,hk,g0x0,wax1,wax2,wax3,j8,q8]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hk,g0x0,wax3,q5,q1,q4,q9,j2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax3,q1,q0,q9,j2]
      ·rcases eqn2 with ⟨q4,q9⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2,j8⟩|⟨q4,q9,j2⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax3,q1,q0,q9,j2]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hs,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hs,wax0,wax1,wax2,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hs,wax0,wax1,wax2,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,ue,hg,hs,lmu2,xmu2,wax2,q5,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,wax2,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,hg,hk,wax0,wax1,wax2,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,ue,hg,hs,lmu2,xmu2,wax2,q5,q7]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,t4,t5,t2,o0,y6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[o5,o2,t4,t5,t2,o0,y6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,j4]
      ·linarith only[o5,o2,t4,t5,t2,o0,y6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,j4]
      ·linarith only[o5,o2,o7,o3,o9,t4,t5,t2,o0,y6,av,ue,hg,hs,lmu,xmu,wax2,q1,q7]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩
      ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,wax2,q5,q0,j4]
      ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,ut,uv,hg,hk,wax0,wax1,wax2,q5,q0,j4]
      ·rcases h.vCases with q4|⟨q4,q9,j2,j8,f7,f8⟩
       ·rcases nearDiv53 nuq2 with q8|⟨q8,f1⟩
        ·linarith only[o5,o2,o4,t4,t5,t2,o0,um,ut,hk,g0x0,wax0,wax1,wax2,q5,q7,q4,q8]
        ·rcases nearDiv53 nuq with j6|⟨j6,f3⟩
         ·linarith only[o5,o2,o4,t4,t5,t2,o0,um,ut,hk,g0x0,wax0,wax1,wax2,q1,q7,q4,j6]
         ·rcases step53 w (0) with f2|f2
          ·linarith only[o5,o7,t2,o0,y6,h.oddLimit,un,ue,yn,hk,g0x0,wax0,wax1,wax2,q7,q4,f2]
          ·rcases h.uCases with f4|⟨f4,g7,y3,y4,y5⟩
           ·linarith only[o5,o2,o3,t4,t5,t2,o0,y6,re,hs,g0x0,wax0,wax1,wax2,q7,f2,f4]
           ·linarith only[o5,o2,o7,t2,o0,uk,ur,hk,g0x0,wax0,wax1,wax2,q7,q4,f4,g7]
       ·have vr:=hv q4
        rcases nearDiv53 nuq2 with q8|⟨q8,f1⟩
        ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,hk,g0x0,wax0,wax1,wax2,q5,q7,q4,f8,q8]
        ·rcases nearDiv53 nuq with j6|⟨j6,f3⟩
         ·linarith only[o5,o2,o4,t4,t5,t2,o0,y6,hk,g0x0,wax0,wax1,wax2,q1,q7,q4,f8,j6]
         ·rcases splitGap53 h.q.hp (by decide) (0) with f2|f2
          ·linarith only[o2,vr,f2]
          ·linarith only[o5,o2,o7,t4,t5,t2,o0,y6,hk,g0x0,wax0,wax1,wax2,q7,q4,f8,f2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q5|q5
   ·rcases nu with q1|q1
    ·linarith only[o2,o7,o3,o9,t4,t5,t2,o0,y6,av,cm,hk,hX,lmu2,xmu2,g0x0,y2,y,q5,q1]
    ·linarith only[o2,o7,o3,o9,t4,t5,t2,o0,y6,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,q5,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[o2,o7,o3,o9,t4,t5,t2,o0,y6,av,cm,hs,xmu2,lmu,xmu,g0x0,y2,y,q5,q0]
     ·linarith only[o2,o4,t4,t5,t2,o0,y6,ut,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,q5,q1,q0]
    ·rcases nu with q0|q0
     ·linarith only[o2,o7,o3,o9,t4,t5,t2,o0,y6,av,ue,cm,hs,lmu,xmu,g0x0,y2,y,q6,q0]
     ·rcases h.bucket hg with q4|⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9⟩
      ·linarith only[g0x0,q4]
      ·linarith only[o2,o7,t4,t5,t2,o0,ut,uv,ue,hk,rv,xmu2,g0x0,y2,y,q1,q6,q0,q9]
      ·rcases h.vCases with q8|⟨q8,f1,g9,g6,y0,g3⟩
       ·rcases nearDiv53 nuq with j6|⟨j6,f3⟩
        ·linarith only[o2,o4,t4,t5,t2,o0,um,ut,hk,xmu2,y2,y,q1,q6,q0,q4,q9,q8,j6]
        ·rcases step53 w (0) with f2|f2
         ·linarith only[o7,t2,o0,y6,h.oddLimit,un,ue,yn,hk,xmu,y2,y,q6,q4,q9,q8,j6,f3,f2]
         ·rcases h.uCases with f4|⟨f4,g7,y3,y4,y5⟩
          ·linarith only[o2,o3,t4,t5,t2,o0,y6,re,hs,xmu,y2,y,q6,q4,q9,j6,f3,f2,f4]
          ·linarith only[o2,o7,t2,o0,uk,ur,hk,xmu,y2,y,q6,q4,q9,q8,j6,f3,f4,g7]
       ·have vr:=hv q8
        rcases nearDiv53 nuq with j6|⟨j6,f3⟩
        ·linarith only[o2,o4,t4,t5,t2,o0,y6,hk,xmu2,y2,y,q1,q6,q0,q4,q9,q8,g3,j6]
        ·rcases splitGap53 h.q.hp (by decide) (0) with f2|f2
         ·linarith only[o2,vr,f2]
         ·linarith only[o2,o7,t4,t5,t2,o0,y6,hk,xmu,y2,y,q6,q4,q9,q8,g3,j6,f3,f2]
      ·linarith only[o2,o7,t4,t5,t2,o0,ut,uv,ue,cm,hk,rv,xmu2,y2,y,q1,q6,q0,q9]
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
   ·rcases extra with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j7]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,j1]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j9]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7⟩|⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7⟩|⟨q5,j1,j7,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases step53 r (358) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (178) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q0]
     ·rcases h.uCases with q0|⟨q0,q2,q7,j4,f0⟩
      ·rcases h.vCases with q4|⟨q4,q9,j2,j8,f7,f8⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,j7,q1,q0,q4]
       ·rcases splitGap53 h.q.hp (by decide) (179) with q8|q8
        ·linarith only[h.q.he.2,hg,high.eq,wax0,q9,j8,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j7,q0,q4,q9,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,j7,q2,q7]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1,j7,j9,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q5,q1]
     ·rcases extra with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q7]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases step53 p (1653) with q0|q0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,j0,q0]
      ·rcases h.vCases with q4|⟨q4,q9,j2,j8,f7,f8⟩
       ·rcases step53 k (426) with q8|q8
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j7,j0,q0,q4,q8]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j7,j9,j0,q4,q8]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j9,j0,q4,q9,f8]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases h.vCases with q0|⟨q0,q2,q7,j4,f0,g8⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,j0,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j7,q0,q2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,j0]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,j0]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1,j7,j9,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q2]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q5,j7,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q5,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j1,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j1,j9,q6]
    ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9⟩|⟨q5,j1,j7,j9,f6⟩|⟨q5,j1,j7,j9,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7⟩|⟨q0,q2⟩|⟨q0,q2,q7,j4⟩|⟨q0,q2,q7⟩|⟨q0,q2,q7,_⟩|⟨q0,q2⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q2]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q5,j7,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q5,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j1,j9,q6]
     ·rcases extra with ⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0⟩|⟨q1,q6⟩|⟨q1,q6,j0,j3⟩|⟨q1,q6,j0⟩|⟨q1,q6,j0,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j1,j9,q6]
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
