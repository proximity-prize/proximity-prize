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
theorem pay72PriceProofG25663x162:MixRules62 .psi 1024 ⟨27946993183,26847897382,-29999997000,5015298822,19460820723,-24476103545,-4227591501,0,30000000000,30000005000,545261953,813912350,-10390019563,100,1008593595,0,458371876⟩ 371717383:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,f6,f9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·rcases mix with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q9,f9,j8]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q9,f9,j8,f8]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases step53 T (2049) with q4|q4
      ·rcases splitGap53 h.modT (by decide) (512) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,ue,ezr,erz,az,hz.hw,q3,q9,q6,q2,q7]
       ·linarith only[un,q4,q7]
      ·rcases splitGap53 h.modT (by decide) (512) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q3,q9,q6,q2,q4,q7]
       ·rcases step53 w (0) with j6|j6
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,re,ue,ezr,erz,q3,q9,q2,q7,j6]
        ·rcases splitGap53 h.modT (by decide) (514) with f0|f0
         ·rcases h.uCases with f1|⟨f1,y0,g5,y1,y3⟩
          ·rcases step53 p (1976) with f3|f3
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,erz,az,q3,q9,q6,q2,j6,f0,f1,f3]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,erz,az,q3,q9,q6,q2,j6,f1,f3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q3,q9,q6,q2,q7,f1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,q3,q9,q2,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,ue,ezr,erz,az,hz.hw,q3,q9,q6,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9,g2⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q9,q5,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,av,ezr,erz,q3,q9,q5,q2,j0,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,q6,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q9,q1,q2,q4,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q9,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q3,q9,q1,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f7⟩|j6|j6|j6
        ·linarith only[q1,j6]
        ·linarith only[q6,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q9,q1,q2,q7,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q9,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q9,q1,q2,q4,j6,f7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q9,q1,j1,j3,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,j6]
       ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f7⟩|j6|j6|j6
        ·linarith only[q1,j6]
        ·linarith only[q6,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q9,q1,q2,q4,f2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q9,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4,j6,f7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j1,j3,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,ut,av,erz,q3,q9,q1,j3,q2,q4,q7]
       ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f7⟩|j6|j6|j6
        ·linarith only[q1,j6]
        ·linarith only[q6,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q9,q1,j3,q2,q4,q7,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q9,q1,q2,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4,j6,f7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j1,j3,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,ezr,erz,q3,q9,q1,q2,q4,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q9,q1,j1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j1,q2,q4,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,q3,q9,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q9,q1,j1,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,q3,q9,q1,j1,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q9,q1,q2,j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q9,q1,j3,q2,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q9,q1,q2,j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ue,ezr,erz,az,hz.hw,q3,q9,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9,g2⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q9,q5,q2,j0]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q9,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q9,q1,j1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ue,ezr,erz,az,hz.hw,q3,q9,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9,g2⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q9,q5,q2,j0]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q9,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q9,q1,j1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q9,q5,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases mix with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q9,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q9,j2,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q9,q5,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f6⟩|⟨q3,q9,f6⟩|⟨q3,q9⟩
  ·rcases hf with q5|q5
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩
    ·rcases h.fix with q0|⟨q0,q2,q8⟩
     ·rcases splitGap53 h.q.hp (by decide) (1023) with q4|q4
      ·rcases step53 p (40909) with q7|q7
       ·rcases step53 w (-10246) with j6|j6
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,ie,q7,j6]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with f0|f0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q4,j6,f0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,av,cm,hg,q9,q5,q6,q0,q4,f0]
       ·rcases step53 w (-10246) with j6|j6
        ·rcases step53 p (40913) with f0|f0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,uk,lf,q0,q4,j6,f0]
         ·rcases step53 w (-10247) with f1|f1
          ·rcases step53 p (40920) with f3|f3
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,uk,lf,q0,q4,f1,f3]
           ·rcases step53 w (-10248) with f5|f5
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,cm,hg,lf,q9,q5,q6,q0,q4,d10x0]
             ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,cm,hg,lf,q9,q5,q6,q0,q4,f5,d10x0]
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q4,f5,d10x0]
             ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,cm,hg,lf,q9,q5,q6,q0,q4,f1,d10x0]
          ·rcases splitMultiple53 hb0 (by decide) (-49) with f3|f3
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q4,f1,f3]
           ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,cm,hg,lf,q9,q5,q6,q0,q4,j6,f3]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with f0|f0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q4,j6,f0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hK,h.bi,h.cz,ut,cm,hg,ie,q9,q5,q6,q0,q4,q7,f0]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q7|q7
       ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,uv,cm,hg,ie,lf,q9,q6,q0,q4,q7]
       ·linarith only[h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,q9,q6,q0,q4,q7]
     ·linarith only[h.q.hL,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,uk,cm,hg,ie,q9,q5,q6,q2,q8]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,q9,q5,q1,j1]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q9,q5,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q9,q5,j1]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
  ·rcases hf with q5|q5
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q9,q5,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q9,q5,q1,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q9,q5,q0,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q9,q5,q0,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q9,q5,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q9,q5,q1,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q9,q5,q0,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q9,q5,q0,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
  ·rcases id hp with q5|⟨q5,j2⟩|q5
   ·linarith only[q3,q5]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,q3,f6,j2,j1]
    ·linarith only[q5,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[q5,q6]
    ·linarith only[q5,q1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,f6,q5,q6]
  ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,j2]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,q3,f6,j2]
  ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,j2]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,q3,q9,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t6:=h.q.hc;have t8:=h.q.hi;have w0:=h.q.ha;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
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
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,hL,wax1,q5,q0,q2]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,q1,q2,j5]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,q1,q2,j5]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,q1,q0,q8]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,hL,wax0,wax1,q1,q2]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,q1,q2,j5]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,q1,q2,j5]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,q1,q0,q8]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,hL,wax1,q5,q4,j0]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,q0,j0,j9]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,q0,j0,j9]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,q0,q4,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,hL,wax1,q5,q4,j0]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,q0,j0,j9]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,q0,j0,j9]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,q0,q4,j4]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,q1,q0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,q1,q0,j4]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q0,q2]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q0,j5]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,wax3,q1,j5]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax3,q1,q0,q8]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q0,q2]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,wax3,q1,j5]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,wax3,q1,j5]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax3,q1,q0,q8]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax1,wax3,q5,q4,j0]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax1,wax3,q5,q4,j9]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,wax3,q0,j9]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax3,q0,q4,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax1,wax3,q5,q4,j0]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax1,wax3,q5,q4,j9]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j9]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax3,q0,q4,j4]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax3,q1,q0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax3,q1,q0,j4]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q0,q2]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q0,j5]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q0,j5]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax3,q1,q0,q8]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q2⟩
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q4,j0]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q4,j9]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax1,wax3,q5,q0,j9]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax3,q5,q0,q4,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q2,q4]
       ·linarith only[hg,q2,q4]
       ·linarith only[hg,q2,q4]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax3,q1,q0,j4]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax1,wax3,q5,q4,j0]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax1,wax3,q5,q4,j9]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax1,wax3,q0,j9]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax3,q0,q4,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax1,wax3,q5,q4,j0]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax1,wax3,q5,q4,j9]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,ie,hs,g0x0,wax1,wax3,q5,q1,j9]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,ie,hs,g0x0,wax3,q5,q1,q4,j4]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax3,q1,q0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax3,q1,q0,j4]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax2,q5,q0,q2]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax2,q5,q0,j5]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax2,q5,q0,j5]
      ·linarith only[t6,t2,t8,h.q.hs,h.bi,w4,t1,o8,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q5,q8]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax2,q5,q0,q2]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax2,q5,q0,j5]
      ·linarith only[t6,t2,t8,t4,w0,w7,w8,w4,t1,o8,av,hg,hs,wax0,wax2,q5,q0,j5]
      ·linarith only[t6,t2,t8,h.q.hs,h.bi,w4,t1,o8,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q5,q8]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax2,q5,q0,q2]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax2,q5,q0,j5]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax2,q5,q0,j5]
      ·linarith only[t6,t2,t8,h.q.hs,h.bi,w4,t1,o8,av,uk,ur,hs,rv,lmu,g0x0,wax2,q1,q8]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax2,q5,q0,q2]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax2,q5,q0,j5]
      ·linarith only[t6,t2,t8,w7,w8,w4,t1,ut,uv,hg,ie,hs,wax0,wax2,q5,q0,j5]
      ·linarith only[t6,t2,t8,h.bi,w4,t1,o8,ut,uk,ur,hs,rv,g0x0,wax0,wax2,q8]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q5|q5
   ·rcases nu with q1|q1
    ·linarith only[t2,t8,t4,w0,w7,w8,w4,t1,o8,av,cm,hs,hL,lmu2,g0x0,y2,y,q5,q1]
    ·linarith only[t2,t8,w0,w7,w8,w4,t1,o8,av,ue,cm,ie,hs,lmu2,g0x0,y2,y,q5,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[t2,t8,t4,w0,w7,w8,w4,t1,o8,av,cm,hs,lmu,g0x0,y2,y,q5,q1,q0]
     ·linarith only[t2,t8,w7,w8,w4,t1,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,q5,q1,q0]
    ·rcases nu with q0|q0
     ·linarith only[t2,t8,w0,w7,w8,w4,t1,o8,av,ur,cm,hs,rv,lmu,g0x0,y2,y,q6,q0]
     ·linarith only[t2,t8,h.bi,w4,t1,ut,uk,ur,cm,ie,hs,rv,g0x0,y2,y,q1,q6,q0]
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
   ·rcases extra with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7,_⟩|⟨q5,j2⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j7]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7,_⟩|⟨q5,j2⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases step53 w (1126) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,j2,q1]
     ·rcases h.uCases with q0|⟨q0,q2,q8,j5,f4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,j2,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,j2,q2,q8]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7,_⟩|⟨q5,j2⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax3,j8]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7,_⟩|⟨q5,j2⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases splitGap53 h.q.hp (by decide) (358) with q1|q1
     ·rcases step53 r (716) with q0|q0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax2,j7,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,j7,q1]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2,j7,j8,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q5,q1]
     ·rcases extra with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8,_⟩|⟨q0,q2⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases splitGap53 h.q.hp (by decide) (341) with q4|q4
       ·rcases splitGap53 h.modT (by decide) (343) with q7|q7
        ·rcases step53 r (682) with j6|j6
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j6]
         ·rcases h.vCases with f0|⟨f0,g7,y9,o0,g8,o1⟩
          ·rcases h.uCases with f1|⟨f1,y0,g5,y1,y3⟩
           ·rcases splitGap53 h.modT (by decide) (342) with f3|f3
            ·rcases step53 p (1346) with f5|f5
             ·rcases step53 k (853) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q4,j6,f0,f1,f3,d10x0]
              ·linarith only[h.q.he.2,h.q.hi,un,high.eq,g0x0,wax0,q6,q4,f3,f5,d10x0]
             ·rcases step53 k (853) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q4,j6,f0,f1,f5,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax1,wax2,q6,q0,q8,q4,j6,f0,f1,f3,d10x0]
            ·rcases step53 k (853) with f5|f5
             ·rcases step53 b (0) with d10x0|d10x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·linarith only[lm,high.eq,g0x0,wax0,q4,j6,f5,d11x0]
               ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q7,j6,f0,f1,d10x0,d11x0]
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q4,q7,j6,f0,f1,d10x0]
             ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax1,wax2,q6,q0,q8,q4,q7,j6,f0,f1,f5]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q4,g5]
          ·linarith only[q5,g8]
        ·rcases step53 r (682) with j6|j6
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j6]
         ·rcases h.vCases with f0|⟨f0,g7,y9,o0,g8,o1⟩
          ·rcases h.uCases with f1|⟨f1,y0,g5,y1,y3⟩
           ·rcases step53 p (1310) with f3|f3
            ·rcases step53 b (0) with f5|f5
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q4,j6,f3,d10x0]
              ·rcases step53 T (1379) with d11x0|d11x0
               ·rcases step53 p (1295) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q6,q4,j6,d11x0,d12x0]
                ·rcases step53 k (852) with d13x0|d13x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d13x0]
                 ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,q6,q4,f3,d10x0,d11x0,d13x0]
               ·rcases step53 k (852) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q6,q8,j6,f0,f1,f5,d10x0,d12x0]
             ·rcases step53 T (1379) with d10x0|d10x0
              ·rcases step53 p (1295) with d11x0|d11x0
               ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q6,q4,j6,d10x0,d11x0]
               ·rcases step53 k (852) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.he.2,h.bi,un,high.eq,g0x0,wax0,q6,q4,f3,f5,d10x0,d12x0]
              ·rcases step53 k (852) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q4,j6,f0,f1,f5,d11x0]
            ·rcases step53 b (0) with f5|f5
             ·rcases step53 i (0) with d10x0|d10x0
              ·rcases step53 k (853) with d11x0|d11x0
               ·linarith only[lm,high.eq,g0x0,wax0,q4,j6,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,wax2,q0,q8,q4,q7,j6,f0,f1,f5,d11x0]
              ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,q7,j6,f0,f1,f3,f5,d10x0]
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q8,q4,q7,j6,f0,f1,f3,f5]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q4,g5]
          ·linarith only[un,q7,g8]
       ·rcases h.vCases with q7|⟨q7,f2,g0,g3,g1,g4⟩
        ·rcases h.uCases with j6|⟨j6,f7,g9,y4,y5⟩
         ·rcases step53 p (1328) with f0|f0
          ·rcases step53 T (1364) with f1|f1
           ·rcases step53 k (853) with f3|f3
            ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q6,f0,f1,f3]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q7,j6,f0,f1,f3]
           ·rcases step53 k (853) with f3|f3
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,q8,q4,j6,f3]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q4,q7,j6,f0,f3]
          ·rcases step53 k (853) with f1|f1
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,q8,q4,j6,f0,f1]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q4,q7,j6,f1]
         ·rcases step53 k (853) with f0|f0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f1|f1
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q4,f0,f1]
           ·rcases step53 r (684) with f3|f3
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,q4,f1,f3]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,q8,q7,f0,f3]
          ·rcases step53 r (684) with f1|f1
           ·linarith only[hg,high.eq,wax0,g9,f0,f1]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q7,f0,f1]
        ·linarith only[q5,g1]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (341) with q0|q0
      ·rcases step53 r (682) with q4|q4
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j2,q4]
       ·rcases h.vCases with q7|⟨q7,f2,g0,g3,g1,g4⟩
        ·rcases step53 p (3358) with j6|j6
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j2,j8,q0,j6]
         ·rcases step53 k (853) with f0|f0
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j7,j1,q0,q4,q7,j6,f0]
          ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,q5,j8,q1,j1,q0,q4,q7,f0]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q7,f2]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q5,j2,j7,j8,j1,q0]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases h.vCases with q0|⟨q0,q2,q8,j5,f4,o2⟩
      ·rcases step53 b (0) with q4|q4
       ·rcases step53 k (853) with q7|q7
        ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j2,q0,q7]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j8,j1,q0,q4,q7]
       ·linarith only[h.q.he.2,h.bi,j2,q0,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j7,q0,q2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j2,j8,j1]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j2,j8,j1]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2,j7,j8,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8,_⟩|⟨q0,q2⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·rcases splitGap53 h.q.hp (by decide) (341) with q4|q4
        ·rcases splitGap53 h.modT (by decide) (855) with q7|q7
         ·rcases step53 r (682) with j6|j6
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j6]
          ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q2,q4,q7,j6]
         ·rcases step53 r (682) with j6|j6
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j6]
          ·rcases h.vCases with f0|⟨f0,g7,y9,o0,g8,o1⟩
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,y7,q6,q2,q4,j6,f0]
           ·linarith only[un,q7,g8]
        ·rcases h.vCases with q7|⟨q7,f2,g0,g3,g1,g4⟩
         ·rcases h.uCases with j6|⟨j6,f7,g9,y4,y5⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,y7,q6,q2,q4,q7,j6]
          ·rcases step53 k (1109) with f0|f0
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,q6,q2,q4,f0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,eq7,y7,q6,q2,q7,g9,f0]
         ·linarith only[q5,g1]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q5,j2,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q5,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j2,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j2,j8,q6]
    ·rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2,j7,j8,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8,_⟩|⟨q0,q2⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q2]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q5,j2,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q5,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j2,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j2,j8,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y,y2]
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
theorem pay71PriceProofG25663x354:MixRules62 .skip 256 ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,f6,f9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,q3,f6,f9]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q9,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,ezr,erz,az,hz.hw,q3,q9,q5,q2]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,q6]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q2⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[q6,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q9,j1,j3,q0]
     ·rcases step53 p (351) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
       ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,hz.hw,q3,q0,q4,q7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,ez,erz,az,q3,q9,q1,q7]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q0,q7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,ut,ez,erz,az,q3,q9,q1,q4,q7]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,q3,q9,q1,j1,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q3,q9,q1,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,q3,q9,q1,j1,j3]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q2⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[q6,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q3,q9,q1,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q9,q1,j3,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q3,q9,q1,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q3,q9,q1,q0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q9,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ez,ezr,erz,az,q3,q9,q5,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,q3,q9,q5,q1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,q3,q9,q1,j1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,q3,q9,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ez,ezr,erz,az,q3,q9,q5,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,q3,q9,q5,q1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,q3,q9,q1,j1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,q3,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f6⟩|⟨q3,q9,f6⟩|⟨q3,q9⟩
  ·rcases h.fix with q5|⟨q5,j2,j7⟩
   ·rcases hf with q1|q1
    ·rcases step53 p (10189) with q0|q0
     ·rcases step53 w (-2566) with q4|q4
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,ie,q0,q4]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q7|q7
       ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,ie,q9,q5,q1,q4,q7]
       ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,hg,ie,q9,q5,q1,q7]
     ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
      ·rcases step53 w (-2566) with q7|q7
       ·rcases step53 r (511) with j6|j6
        ·rcases step53 p (10193) with f0|f0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.hK,uk,lf,q5,q7,j6,f0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f1|f1
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,ie,lf,q9,q5,q4,j6,f1]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hg,ie,lf,q9,q5,q1,q7,f1]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,q9,q5,q4,j6]
       ·rcases h.vCases with j6|⟨j6,f7,g9,y4,y5,y6⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with f0|f0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,ie,q9,q5,q0,q4,q7,j6,f0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,hg,ie,q9,q5,q1,q0,j6,f0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,uk,hg,ie,lf,q9,q5,q1,j6,f7,y6]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,q9,q5,q1,q4,j0]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,q9,q5,q1,q4,j0]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,q9,q5,q1,q4,j0]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,q3,q9,q5,q1]
   ·rcases hf with q1|q1
    ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,av,uk,cm,hg,ie,q9,j7,q1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,ie,q3,q9,q5,j2,q1]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q9,q5]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q3,q9,q5]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,q3,f6]
  ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,q3,f6]
  ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,q3,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t6:=h.q.hc;have w4:=h.cz;have w6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[t6,t2,t4,h.q.ha,w6,w4,t1,o8,av,hg,ie,hk,hs,hX,wax0,wax1,q5]
    ·linarith only[t6,h.q.hv.2,w6,h.so,w4,t1,um,ut,uv,hg,ie,hk,hX,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[t6,t2,t4,h.q.ha,w6,w4,t1,o8,av,hg,ie,hk,hs,wax0,wax2,wax3,q5]
    ·linarith only[t6,h.q.hv.2,w6,h.so,w4,t1,um,ut,uv,hg,ie,hk,wax0,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[t6,t2,t4,h.q.ha,w6,w4,t1,o8,av,hg,ie,hk,hs,wax0,wax2,wax3,q5]
    ·linarith only[t6,h.q.hv.2,w6,h.so,w4,t1,um,ut,uv,hg,ie,hk,wax0,wax2,wax3,q5]
   ·linarith only[t6,t2,h.q.hi,w6,w4,t1,o8,ur,ie,hk,hs,rv,g0x0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[t2,t4,h.q.ha,w6,w4,t1,o8,av,cm,ie,hk,hs,hX,xmu,g0x0,y,q5]
   ·linarith only[h.q.hi,w6,w4,t1,un,ut,ur,cm,ie,hk,hs,rv,xmu,g0x0,y,q5]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax2]
   ·rcases step53 r (230) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (114) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q5,q1]
    ·rcases h.uCases with q1|⟨q1,q6,j1,j3,o3⟩
     ·rcases h.vCases with q0|⟨q0,q2,q8,j5,f4,o2⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with q4|q4
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q5,q1,q0,q4]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q1,q0,q4]
      ·rcases splitGap53 h.q.hp (by decide) (115) with q4|q4
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q2,j5,q4]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,q1,q0,q2,q4]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,q6,j1]
   ·rcases splitGap53 h.q.hp (by decide) (102) with q5|q5
    ·rcases step53 k (153) with q1|q1
     ·rcases step53 r (204) with q0|q0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax2,wax3,q5,q1,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax2,wax3,q5,q1]
    ·rcases h.uCases with q1|⟨q1,q6,j1,j3,o3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,wax3,q5,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax2,wax3,q6,j1]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q5|q5
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,q5]
    ·rcases h.uCases with q1|⟨q1,q6,j1,j3,o3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q5,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,wax2,q6,j1]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2,j7,j8,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
       ·rcases h.uCases with q4|⟨q4,j0,j4,j9,g2⟩
        ·rcases splitGap53 h.modT (by decide) (215) with q7|q7
         ·rcases step53 w (341) with j6|j6
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,av,hg,ie,high.eq,wax0,y7,q6,q4,q7,j6]
          ·rcases step53 e (0) with f0|f0
           ·rcases step53 T (853) with f1|f1
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,y7,q6,q4,j6,f1]
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,q4,j6,f0,f1]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q0,q4,q7,f0]
         ·rcases step53 a (0) with j6|j6
          ·rcases step53 r (170) with f0|f0
           ·linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,q0,f0]
           ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,un,av,ie,high.eq,g0x0,wax0,y7,q6,q7,j6,f0]
          ·rcases splitGap53 h.modT (by decide) (216) with f0|f0
           ·rcases step53 e (0) with f1|f1
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,q4,q7,j6,f1]
            ·rcases h.vCases with f3|⟨f3,o4,o5,o6,y8,o7⟩
             ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,y7,q6,q0,q4,f0,f1,f3]
             ·linarith only[un,q7,y8]
           ·rcases step53 k (276) with f1|f1
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,f1]
            ·rcases h.vCases with f3|⟨f3,o4,o5,o6,y8,o7⟩
             ·rcases step53 p (789) with f5|f5
              ·rcases step53 T (868) with d10x0|d10x0
               ·rcases step53 a (1) with d11x0|d11x0
                ·linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,g0x0,eq7,q6,f1,f5,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,hg,ie,high.eq,eq7,y7,q6,q4,f0,f1,f3,d11x0]
               ·rcases splitGap53 h.modT (by decide) (217) with d11x0|d11x0
                ·linarith only[q4,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,hg,ie,high.eq,eq7,y7,q4,j6,f1,d11x0]
              ·rcases step53 e (0) with d10x0|d10x0
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,q4,j6,f0,d10x0]
               ·rcases step53 b (0) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,high.eq,g0x0,eq7,y7,q6,q0,q4,f0,f1,f3,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,g0x0,eq7,y7,q6,q0,q4,j6,f1,f3,f5,d10x0,d11x0]
             ·linarith only[un,f0,y8]
        ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,j4,q7]
         ·rcases splitGap53 h.modT (by decide) (213) with j6|j6
          ·rcases step53 p (817) with f0|f0
           ·rcases step53 k (277) with f1|f1
            ·linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,q6,q4,j6,f0,f1]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,eq7,y7,q6,q4,j6,f0,f1]
           ·rcases step53 k (277) with f1|f1
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,y7,q6,q7,j6,f1]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,eq7,y7,q6,q4,j4,j6,f1]
          ·rcases step53 a (3) with f0|f0
           ·rcases step53 k (277) with f1|f1
            ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,q7,f0,f1]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,g0x0,eq7,y7,q6,q4,j4,f1]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f1|f1
            ·linarith only[ay,f0,f1]
            ·rcases step53 r (172) with f3|f3
             ·linarith only[h.q.hv.1,hg,ie,lm,q7,f0,f3]
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,q6,f3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q5,j2,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax0,y7,q5,j2,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j2,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j2,j8]
    ·rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2,j7,j8,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q6]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,q5,j7,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax1,ge8,q5,j2,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j2,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j2,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q5|⟨q5,j2,j7⟩|q5
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y,q5]
   ·linarith only[h.q.he.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q5,j7]
   ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,ie,lm,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x262:MixRules62 .aux 1024 ⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩ 701803591:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,f6,f9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·rcases mix with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,un,ezr,q3,q9,f6,f9,j8,q1]
    ·rcases step53 k (-1) with q0|q0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,q3,q9,f6,f9,j8,q1,q0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,kwz,q3,q9,f6,f9,j8,q0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,q3,q9,f6,f9,j8,q1,q6,j1]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,q3,q9,f6,f9,j8,q1,q6,j1]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,q3,q9,f6,f9,j8,q1,q6,j1]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,q3,q9,f6,f9,j8,q1,q6,j1,j3]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,q3,q9,f6,f9,j8,q1,q6,j1,j3]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,q3,q9,f6,f9,j8,f8]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q9,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,ezr,erz,q3,q9,q6,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9,g2⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,q3,q9,q5,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,av,ezr,erz,az,q3,q9,q5,q2,j0,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,q3,q9,q5,q1,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ut,ez,q3,q9,q5,q1,q6,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q9,j1,j3,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.floor,ut,ez,erz,q3,q9,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,q3,q9,q1,q2,q4,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,erz,q3,q9,q5,q1,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,q2,q4,j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,q3,q9,q5,q1,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j1,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,q3,q9,q1,j1,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,j3,q2,j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q9,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q9,q1,j3,q2,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q9,q1,q2,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,q3,q9,q5,q1,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q6,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,j3,q2,j0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q4]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f2⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,q3,q9,q1,j3,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q9,q1,q2,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q1,q2,q7,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j3,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q9,q1,q2,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,q3,q9,q5,q1,j3,q2,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q9,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9,g2⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,q3,q9,q5,q2,j0]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,q3,q9,q5,q1,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q3,q9,q5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q9,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1,j3⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9,g2⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,q3,q9,q5,q2,j0]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,q3,q9,q5,q1,q6,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q3,q9,q5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q9,q1,j1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5,f4⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q9,q5,q1,j3,q2]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases mix with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q3,q0]
     ·rcases h.neg hz with q4|⟨q4,j0⟩
      ·rcases h.vCases with q7|⟨q7,f2,g0,g3,g1,g4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,q9,q5,j2,j7,q1,q0,q7]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q3,q9,j2,j7,q4,q7,g3,g4,ve]
      ·rcases h.vCases with q7|⟨q7,f2,g0,g3,g1,g4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,q9,q5,j2,j7,q1,q0,q4,q7]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q3,q9,j2,j7,j0,q7,g4,ve]
    ·rcases h.uCases with q0|⟨q0,q2,q8,j5,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q4|q4
      ·linarith only[h.q.hv.1,ez,kwz,q3,q4]
      ·rcases h.vCases with q7|⟨q7,f2,g0,g3,g1,g4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,ez,q9,q5,j2,j7,q1,q0,q4,q7]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[q1,g1]
     ·rcases h.neg hz with q4|⟨q4,j0⟩
      ·rcases splitGap53 h.modT (by decide) (2) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uv,uk,ez,q3,q9,j2,j7,q6,q0,q8,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ez,q3,q9,j2,j7,q0,q4,q7]
      ·rcases splitGap53 h.q.hp (by decide) (127) with q7|q7
       ·linarith only[h.q.hv.1,ez,kwz,q3,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,uv,q9,q5,j2,j7,q6,q0,q8,q4,q7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,um,ut,uk,ez,kwz,q3,q9,j2,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,uk,ez,kwz,q9,q5,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f6⟩|⟨q3,q9,f6⟩|⟨q3,q9⟩
  ·rcases hf with q5|q5
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,uk,cm,hg,lf,q9,q5,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,q9,q5,q1,j1]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q9,q5,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q9,q5,j1]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
  ·rcases hf with q5|q5
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,q3,q9,q5,q1,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,q3,q9,q5,q1,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,q3,q9,q5,q0,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,q3,q9,q5,q0,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q9,q5,q1,q8]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q9,q5,q1,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q9,q5,q0,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
     ·rcases costs53 mix hp with ⟨q4,j0⟩|⟨q4,j0,j4⟩|⟨q4,j0,j4⟩|⟨q4,j0⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q9,q5,q0,q2,j4]
      ·linarith only[q3,q4]
      ·linarith only[q3,q4]
  ·rcases id hp with q5|⟨q5,j2⟩|q5
   ·linarith only[q3,q5]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·linarith only[q3,q6]
    ·rcases hf with q0|q0
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,q3,f6,j2,j1,q0]
     ·rcases h.vCases with q4|⟨q4,j0,j4,j9,g2,g6⟩
      ·rcases h.uCases with q7|⟨q7,f2,g0,g3,g1⟩
       ·rcases h.bucket hg with j6|⟨j6,f7⟩|⟨j6,f7⟩|⟨j6,f7⟩
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,ef,gr,her,q3,f6,j2,j1,q4,q7,j6]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q5,j2,j1,q0,q7,j6,f7]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q5,j2,j1,q0,q7,j6,f7]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q5,j2,j1,q0,q7,j6,f7]
       ·rcases h.cash67 with j6|⟨j6,f7⟩
        ·linarith only[f2,j6]
        ·rcases step53 r (1025) with f0|f0
         ·linarith only[hg,hw,q0,g0,f0]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,cm,q3,f6,j2,j1,q0,g0,f7,f0]
      ·rcases step53 r (1025) with q7|q7
       ·linarith only[hg,q5,q0,j0,j9,q7]
       ·rcases h.bucket hg with j6|⟨j6,f7⟩|⟨j6,f7⟩|⟨j6,f7⟩
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,f6,j2,j1,q4,g6,q7,j6]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q5,j2,j1,q0,q4,j0,g6,j6,f7]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q5,j2,j1,q0,q4,j0,g6,j6,f7]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q5,j2,j1,q0,q4,j0,g6,j6,f7]
    ·linarith only[q5,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[q5,q6]
    ·linarith only[q5,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,f6,q5,q6]
  ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,j2]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,q3,f6,j2]
  ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,j2]
   ·linarith only[q3,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,q3,q9,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have w0:=h.q.ha;have w4:=h.cz;have w6:=h.bi;have w8:=h.so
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
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,hL,hX,wax1,q5,q0,q2]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,q1,q2,q8,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,q1,q2,q8,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,q1,q0,q2,q8]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,hL,hX,wax0,wax1,q1,q2]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,q1,q2,q8,j5]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,q1,q2,q8,j5]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,q1,q0,q2,q8]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,hL,hX,wax1,q5,q4,j0]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,q0,j0,j4,j9]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,q0,j0,j4,j9]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,q0,q4,j0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,hL,hX,wax1,q5,q4,j0]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,q0,j0,j4,j9]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,q0,j0,j4,j9]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,q0,q4,j0,j4]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,q1,q0,j0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,q1,q0,j0,j4]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax1,wax2,wax3,q5,q0,q2]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax1,wax2,wax3,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax3,q1,q8,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax3,q1,q0,q2,q8]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax1,wax2,wax3,q5,q0,q2]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax2,wax3,q1,j5]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax3,q1,q8,j5]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax3,q1,q0,q2,q8]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax1,wax2,wax3,q5,q4,j0]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax1,wax2,wax3,q5,q4,j9]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax3,q0,j4,j9]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax3,q0,q4,j0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax1,wax2,wax3,q5,q4,j0]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax1,wax2,wax3,q5,q4,j9]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax3,q0,j4,j9]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax3,q0,q4,j0,j4]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax3,q1,q0,j0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax3,q1,q0,j0,j4]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax1,wax2,wax3,q5,q0,q2]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax1,wax2,wax3,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax1,wax2,wax3,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax3,q1,q0,q2,q8]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q2⟩
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax1,wax2,wax3,q5,q4,j0]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax1,wax2,wax3,q5,q4,j9]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hk,g0x0,wax1,wax2,wax3,q5,q0,j9]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hk,g0x0,wax3,q5,q0,q4,j0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q2,q4]
       ·linarith only[hg,q2,q4]
       ·linarith only[hg,q2,q4]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax3,q1,q0,j0,j4]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax1,wax2,wax3,q5,q4,j0]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax1,wax2,wax3,q5,q4,j9]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax2,wax3,q0,j9]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax3,q0,q4,j0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax1,wax2,wax3,q5,q4,j0]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax1,wax2,wax3,q5,q4,j9]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hk,g0x0,wax1,wax2,wax3,q5,q1,j9]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hk,g0x0,wax3,q5,q1,q4,j0,j4]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax3,q1,q0,j0,j4]
      ·rcases eqn2 with ⟨q4,j0⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4,j9⟩|⟨q4,j0,j4⟩
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[hg,q6,q4]
       ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax3,q1,q0,j0,j4]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax2,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax2,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,re,av,hg,hk,lmu2,xmu2,wax2,q5,q8]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax2,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,av,hg,hk,wax0,wax1,wax2,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,re,av,hg,hk,lmu2,xmu2,wax2,q5,q8]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax2,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax2,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w0,w6,w8,w4,t1,o8,re,av,hg,hk,lmu,xmu,wax2,q1,q8]
     ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax2,q5,q0,q2]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax2,q5,q0,j5]
      ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hg,hk,wax0,wax1,wax2,q5,q0,j5]
      ·rcases h.vCases with q4|⟨q4,j0,j4,j9,g2,g6⟩
       ·rcases nearDiv53 nuq2 with q7|⟨q7,f2⟩
        ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hk,g0x0,wax0,wax1,wax2,q5,q8,q7]
        ·rcases nearDiv53 nuq with j6|⟨j6,f7⟩
         ·linarith only[t6,t3,t4,t5,w6,w8,w4,t1,um,ut,hk,g0x0,wax0,wax1,wax2,q1,q8,j6]
         ·rcases h.cash67 with f0|⟨f0,g7⟩
          ·linarith only[t6,h.q.hr,h.q.hK,w6,w4,t1,re,ut,ie,hk,g0x0,wax0,wax1,wax2,q8,q4,f0]
          ·rcases h.uCases with f1|⟨f1,y0,g5,y1,y3⟩
           ·linarith only[t6,h.q.hi,h.q.hK,w6,w4,t1,re,ie,hk,g0x0,wax0,wax1,wax2,q8,q4,f0,f1]
           ·rcases step53 T (7) with f3|f3
            ·rcases splitGap53 h.modT (by decide) (1) with f5|f5
             ·linarith only[t6,t3,t5,w6,w4,t1,uk,hk,g0x0,wax0,wax1,wax2,q8,q4,g7,f1,g5,f5]
             ·linarith only[f1,f3,f5]
            ·rcases splitGap53 h.modT (by decide) (1) with f5|f5
             ·linarith only[um,f3,f5]
             ·linarith only[t6,t3,t4,t5,w6,w4,t1,uk,ur,hk,g0x0,wax0,wax1,wax2,q8,f1,f5]
       ·have vr:=hv q4
        linarith only[t6,t3,t5,w6,w8,w4,t1,o8,hk,g0x0,wax0,wax1,wax2,q8,q4,g6,vr]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q5|q5
   ·rcases nu with q1|q1
    ·linarith only[t3,t4,t5,w0,w6,w8,w4,t1,o8,av,cm,hk,hX,lmu2,xmu2,g0x0,y2,y,q5,q1]
    ·linarith only[t3,t4,t5,w0,w6,w8,w4,t1,o8,av,cm,hk,lmu2,xmu2,lmu,g0x0,y2,y,q5,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[t3,t4,t5,w0,w6,w8,w4,t1,o8,av,cm,hk,lmu,xmu,g0x0,y2,y,q5,q1,q0]
     ·linarith only[t3,t4,t5,w6,w8,w4,t1,um,ut,cm,hk,lmu2,xmu2,g0x0,y2,y,q5,q1,q0]
    ·rcases nu with q0|q0
     ·linarith only[t3,t4,t5,w0,w6,w8,w4,t1,o8,re,av,cm,hk,lmu,xmu,g0x0,y2,y,q6,q0]
     ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
      ·linarith only[g0x0,q4]
      ·linarith only[t5,w6,w4,t1,re,ut,uk,ur,ue,ie,hk,xmu2,g0x0,y2,y,q1,q6,q0,j0]
      ·rcases nearDiv53 nuq with q7|⟨q7,f2⟩
       ·linarith only[t3,t4,t5,w6,w8,w4,t1,um,ut,hk,xmu2,y2,y,q1,q6,q0,q4,j0,q7]
       ·rcases h.vCases with j6|⟨j6,f7,g9,y4,y5,y6⟩
        ·rcases h.cash67 with f0|⟨f0,g7⟩
         ·linarith only[h.q.hr,h.q.hK,w6,w4,t1,re,ut,ie,hk,xmu,y2,y,q6,q4,j0,q7,f2,j6,f0]
         ·rcases h.uCases with f1|⟨f1,y0,g5,y1,y3⟩
          ·linarith only[h.q.hi,h.q.hK,w6,w4,t1,re,ie,hk,xmu,y2,y,q6,q4,j0,q7,f2,j6,f0,f1]
          ·rcases step53 T (7) with f3|f3
           ·rcases splitGap53 h.modT (by decide) (1) with f5|f5
            ·linarith only[t3,t5,w6,w4,t1,uk,hk,xmu,y2,y,q6,q4,j0,q7,f2,j6,g7,f1,g5,f5]
            ·linarith only[f1,f3,f5]
           ·rcases splitGap53 h.modT (by decide) (1) with f5|f5
            ·linarith only[um,f3,f5]
            ·linarith only[t3,t4,t5,w6,w4,t1,uk,ur,hk,xmu,y2,y,q6,q4,j0,q7,f2,f1,f5]
        ·have vr:=hv j6
         linarith only[t3,t5,w6,w8,w4,t1,o8,hk,xmu,y2,y,q6,q4,j0,q7,f2,j6,y6,vr]
      ·linarith only[t5,w6,w4,t1,re,ut,uk,ur,ue,cm,ie,hk,xmu2,y2,y,q1,q6,q0,j0]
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
   ·rcases extra with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7,_⟩|⟨q5,j2⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases step53 r (1023) with q1|q1
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·rcases h.uCases with q0|⟨q0,q2,q8,j5,f4⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,hw,g0x0,wax0,wax1,wax2,j7,q1,q0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,q8]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7,_⟩|⟨q5,j2⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,j2]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7,_⟩|⟨q5,j2⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j8]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7,_⟩|⟨q5,j2⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases step53 r (716) with q1|q1
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·rcases h.uCases with q0|⟨q0,q2,q8,j5,f4⟩
      ·rcases h.vCases with q4|⟨q4,j0,j4,j9,g2,g6⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,la,high.eq,g0x0,wax0,wax1,wax2,j7,q1,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,j7,q0,q4,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,j7,q2,q8]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2,j7,j8,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q5,q1]
     ·rcases extra with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8,_⟩|⟨q0,q2⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases splitGap53 h.q.hp (by decide) (340) with q4|q4
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q4]
       ·rcases h.uCases with q7|⟨q7,f2,g0,g3,g1⟩
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q8,q4,q7]
        ·rcases splitGap53 h.q.hp (by decide) (341) with j6|j6
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,g0,j6]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,q8,j6]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
      ·rcases step53 p (3358) with q4|q4
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j2,j7,j8,j1,q4]
       ·rcases h.vCases with q7|⟨q7,f2,g0,g3,g1,g4⟩
        ·rcases step53 a (0) with j6|j6
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q5,j2,j8,j1,q0,j6]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j2,j7,j1,q4,q7,j6]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j8,j1,q7,f2,g4]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases h.vCases with q0|⟨q0,q2,q8,j5,f4,o2⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,j2,j8,j1,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j7,q0,q2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j2,j8,j1]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j2,j8,j1]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2,j7,j8,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8,_⟩|⟨q0,q2⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q2]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q5,j7,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax0,y7,q5,j2,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j2,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j2,j8,q6]
    ·rcases h.mains60 high with ⟨q5,j2⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8⟩|⟨q5,j2,j7,j8,f8⟩|⟨q5,j2,j7,j8,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8⟩|⟨q0,q2⟩|⟨q0,q2,q8,j5⟩|⟨q0,q2,q8⟩|⟨q0,q2,q8,_⟩|⟨q0,q2⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q2]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q5,j7,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax1,ge8,q5,j2,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j2,j8,q6]
     ·rcases extra with ⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1⟩|⟨q1,q6⟩|⟨q1,q6,j1,j3⟩|⟨q1,q6,j1⟩|⟨q1,q6,j1,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j2,j8,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
