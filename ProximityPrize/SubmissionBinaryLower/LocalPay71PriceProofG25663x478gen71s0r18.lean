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
theorem pay71PriceProofG25663x252:MixRules62 .aux 512 ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q7,f6,g3⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·rcases mix with ⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ue,ezr,kwz,q7,f6,g3,j7]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ue,ezr,kwz,q7,f6,g3,j7,f7]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·linarith only[q2,q1]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,av,ezr,erz,q3,q7,q8,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.pay.floor,av,ezr,erz,q3,q7,q8,q4,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3,g5⟩|⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,av,ezr,erz,az,q3,q7,q2,q4,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,av,ezr,erz,az,q3,q7,q2,q4,j1,j9]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,re,ut,ez,q3,q7,q2,q1,q8,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.limit,re,ut,ez,q3,q7,q2,q1,q8,q4,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j1⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,q3,q7,q1,j3,j8,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,re,ut,q3,q7,q1,q4,q5,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q7,q1,j3,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.limit,ut,erz,q3,q7,q1,j8,q4,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j1⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q1,q4,q6,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ezr,q3,q7,q1,q4,q5,j1,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,hz.hw,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,hz.hw,q3,q7,q1,j8,q4,q5]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.limit,re,ut,q3,q7,q2,q1,j8,q4,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,re,ut,erz,q3,q7,q1,j3,j8,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,re,ut,erz,q3,q7,q1,j3,j8,q4,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j1⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q1,q4,q6,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,j1,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,hz.hw,q3,q7,q1,q4,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,hz.hw,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,hz.hw,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,hz.hw,q3,q7,q1,j8,q4,q5]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,hz.hw,q3,q7,q1,q4,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,hz.hw,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,hz.hw,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q1,q4,q6,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.limit,ut,ez,q3,q7,q2,q1,j8,q4,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j1⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q1,q4,q6,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,j1,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q1,q4,q6,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q7,q1,j8,q4,q5]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q1,q4,q6,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,hz.hw,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·linarith only[q1,q6]
       ·linarith only[q8,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,ezr,q3,q7,q1,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q1,q4,q6,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,q3,q7,q1,j8,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.limit,ut,ez,q3,q7,q2,q1,j8,q4,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·linarith only[q2,q1]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,un,ezr,az,hz.hw,q3,q7,q8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3,g5⟩|⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,un,ez,ezr,az,hz.hw,q3,q7,q2,q4,j1]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,re,ut,ez,q3,q7,q2,q1,q8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,re,ut,q3,q7,q2,q1,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,re,ut,erz,q3,q7,q1,j3,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q2,q1,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q2,q1,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·linarith only[q2,q1]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,un,av,ez,ezr,hz.hw,q3,q7,q8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3,g5⟩|⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,av,ez,ezr,az,hz.hw,q3,q7,q2,q4,j1]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,re,ut,ez,q3,q7,q2,q1,q8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,q3,q7,q1,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,re,ut,q3,q7,q2,q1,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,re,ut,erz,q3,q7,q1,j3,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q2,q1,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0,f5⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,q3,q7,q2,q1,j8,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q1|⟨q1,q8,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q3,q0]
     ·rcases h.neg hz with q5|⟨q5,j1⟩
      ·rcases h.vCases with q6|⟨q6,f4,g7,g8,y1,g6⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.b0,h.cz,h.pay.pos,ut,q7,q2,j0,j5,q1,q0,q5,q6]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,q3,q7,j0,j5,q5,q6,g8,g6,ve]
      ·rcases h.vCases with q6|⟨q6,f4,g7,g8,y1,g6⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,q7,q2,j0,j5,q1,q0,q5,j1,q6]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,kz,q3,q7,j0,j5,j1,q6,g6,ve]
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases h.uCases with q5|⟨q5,j1,j9,f3,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
       ·linarith only[h.q.hv.1,ez,kwz,q3,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.b0,h.cz,h.pay.pos,kwz,q7,q2,j0,j5,q1,q8,q5,q6]
      ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
       ·linarith only[h.q.hv.1,ez,kwz,q3,q6]
       ·rcases step53 T (10) with j2|j2
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,uk,q3,q7,j0,j5,q8,q4,q5,j9,q6,j2]
        ·rcases h.neg hz with j4|⟨j4,g1⟩
         ·rcases splitGap53 h.modT (by decide) (2) with j6|j6
          ·linarith only[um,j2,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,uk,q7,j0,j5,q8,q6,j4,j6]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,um,kwz,q7,q2,j0,j5,q8,q4,j9,q6,j4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.pay.pos,um,ut,uv,uk,ez,kwz,q3,q7,j0,j5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,q7,q2,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f6⟩|⟨q3,q7,f6⟩|⟨q3,q7⟩
  ·rcases h.fix with q2|⟨q2,j0,j5⟩
   ·rcases hf with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·rcases step53 p (20429) with q5|q5
      ·rcases step53 w (-5126) with q6|q6
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,ie,q5,q6]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j2|j2
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.cz,h.pay.floor,ut,cm,q7,q2,q1,q4,q6,j2]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.cz,h.pay.floor,ut,cm,hg,q7,q2,q1,q4,j2]
      ·rcases step53 w (-5126) with q6|q6
       ·rcases h.bucket hg with j2|⟨j2,f8⟩|⟨j2,f8⟩|⟨j2,f8⟩
        ·rcases step53 p (20433) with j4|j4
         ·rcases splitMultiple53 hb0 (by decide) (-49) with j6|j6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.cz,h.pay.floor,ut,q7,q2,q4,j2,j4,j6]
          ·linarith only[h.q.hv.1,h.q.hv.2,ut,lf,q2,q6,j4,j6]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with j6|j6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.b0,h.cz,ut,lf,q7,q2,q1,q4,j2,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,hg,lf,q7,q2,q1,q4,q6,j6]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.cz,h.pay.floor,ut,lf,q7,q2,q1,q4,j2,f8]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.cz,h.pay.floor,ut,lf,q7,q2,q1,q4,j2,f8]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.cz,h.pay.floor,ut,lf,q7,q2,q1,q4,j2,f8]
       ·rcases h.vCases with j2|⟨j2,f8,o3,o4,o5,y5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j4|j4
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.b0,h.cz,ut,cm,q7,q2,q1,q4,q5,q6,j2,j4]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.b0,h.cz,ut,cm,hg,q7,q2,q1,q4,q5,j2,j4]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,uk,cm,hg,lf,q7,q2,q1,q4,j2,f8,y5]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q7,q2,q1,q0,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,q3,q7,q2,q1,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,q3,q7,q2,q1,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases hf with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.floor,um,av,uk,cm,hg,q7,j5,q1,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,q7,q2,j0,q1,q0,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,q3,q7,q2,q1,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,q3,q7,q2,q1,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases hf with q2|q2
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,q3,q7,q2,q1,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,q3,q7,q2,q1,q4,j9]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,q3,q7,q2,q0,q4,j9]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,q3,q7,q2,q0,q4,j9]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q7,q2,q1,q9]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q2,q1,q4,j9]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q2,q0,q4,j9]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j9⟩|⟨q5,j1,j9⟩|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q2,q0,q4,j9]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,j0⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q1,q8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩
    ·linarith only[q3,q1]
    ·linarith only[q3,q8]
    ·rcases hf with q0|q0
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,q3,f6,j0,j3,q0]
     ·rcases h.vCases with q5|⟨q5,j1,j9,f3,g5,g9⟩
      ·rcases h.uCases with q6|⟨q6,f4,g7,g8,y1⟩
       ·rcases h.bucket hg with j2|⟨j2,f8⟩|⟨j2,f8⟩|⟨j2,f8⟩
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ef,gr,her,q3,f6,j0,j3,q5,q6,j2]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q2,j0,j3,q0,q6,j2,f8]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q2,j0,j3,q0,q6,j2,f8]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,f6,q2,j0,j3,q0,q6,j2,f8]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,cm,hg,ef,f6,q2,j0,j3,q0,q5,f4,g7]
      ·rcases step53 r (513) with q6|q6
       ·linarith only[hg,q2,q0,j1,f3,q6]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,q3,f6,j0,j3,q0,q5,j1,g9,q6]
    ·linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q8]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,f6,q2,q8]
  ·rcases costs53 mix hp with ⟨q2,j0⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,j0]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,q3,f6,j0]
  ·rcases costs53 mix hp with ⟨q2,j0⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,j0]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,q3,q7,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w4:=h.q.hc;have w7:=h.q.hi;have w9:=h.q.ha;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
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
   ·rcases nu2 with q2|q2
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,hL,hX,wax1,q2,q0,q4]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,q1,q4,q9,f0]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,q1,q4,q9,f0]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,q1,q0,q4,q9]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,hL,hX,wax0,wax1,q1,q4]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,q1,q4,q9,f0]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,q1,q4,q9,f0]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,q1,q0,q4,q9]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q8⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,hL,hX,wax1,q2,q5,j1]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,q0,j1,j9,f3]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,q0,j1,j9,f3]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,q0,q5,j1,j9]
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,hL,hX,wax1,q2,q5,j1]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,q0,j1,j9,f3]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,q0,j1,j9,f3]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,q0,q5,j1,j9]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,q1,q0,j1,j9]
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,q1,q0,j1,j9]
   ·rcases nu2 with q2|q2
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax1,wax2,wax3,q2,q0,q4]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax1,wax2,wax3,q2,q0,f0]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax3,q1,q9,f0]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax3,q1,q0,q4,q9]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax1,wax2,wax3,q2,q0,q4]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q1,f0]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax3,q1,q9,f0]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax3,q1,q0,q4,q9]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q8⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,j1]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,f3]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax3,q0,j9,f3]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax3,q0,q5,j1,j9]
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,j1]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,f3]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax3,q0,j9,f3]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax3,q0,q5,j1,j9]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax3,q1,q0,j1,j9]
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax3,q1,q0,j1,j9]
   ·rcases nu2 with q2|q2
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax1,wax2,wax3,q2,q0,q4]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax1,wax2,wax3,q2,q0,f0]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax1,wax2,wax3,q2,q0,f0]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax3,q1,q0,q4,q9]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax1,wax2,wax3,q2,q5,j1]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax1,wax2,wax3,q2,q5,f3]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hk,g0x0,wax1,wax2,wax3,q2,q0,f3]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hk,g0x0,wax3,q2,q0,q5,j1,j9]
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax3,q1,q0,j1,j9]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q8⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,j1]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,f3]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax2,wax3,q0,f3]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax3,q0,q5,j1,j9]
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,j1]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,f3]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hk,g0x0,wax1,wax2,wax3,q2,q1,f3]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hk,g0x0,wax3,q2,q1,q5,j1,j9]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax3,q1,q0,j1,j9]
      ·rcases eqn2 with ⟨q5,j1⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9,f3⟩|⟨q5,j1,j9⟩
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[hg,q8,q5]
       ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax3,q1,q0,j1,j9]
   ·rcases nu2 with q2|q2
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax2,q2,q0,q4]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax2,q2,q0,f0]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax2,q2,q0,f0]
      ·linarith only[w4,w0,w1,w9,m4,m5,m2,t8,t5,re,av,ue,hg,hk,lmu2,xmu2,wax2,q2,q9]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax2,q2,q0,q4]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax2,q2,q0,f0]
      ·linarith only[w4,w0,w7,w1,w9,m4,m5,m2,t8,t5,av,hg,hk,wax0,wax1,wax2,q2,q0,f0]
      ·linarith only[w4,w0,w1,w9,m4,m5,m2,t8,t5,re,av,ue,hg,hk,lmu2,xmu2,wax2,q2,q9]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax2,q2,q0,q4]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax2,q2,q0,f0]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax2,q2,q0,f0]
      ·linarith only[w4,w0,w1,w9,m4,m5,m2,t8,t5,re,av,ue,hg,hk,lmu,xmu,wax2,q1,q9]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax2,q2,q0,q4]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax2,q2,q0,f0]
      ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,uv,hg,hk,wax0,wax1,wax2,q2,q0,f0]
      ·rcases h.vCases with q5|⟨q5,j1,j9,f3,g5,g9⟩
       ·rcases nearDiv53 nuq2 with q6|⟨q6,f4⟩
        ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,hk,g0x0,wax0,wax1,wax2,q2,q9,q5,q6]
        ·rcases nearDiv53 nuq with j2|⟨j2,f8⟩
         ·linarith only[w4,w0,w3,m4,m5,m2,t8,um,ut,hk,g0x0,wax0,wax1,wax2,q1,q9,q5,j2]
         ·rcases h.cash67 with j4|⟨j4,g1⟩
          ·linarith only[w4,h.q.hr,h.q.hK,m4,m2,t8,re,ut,ue,hk,g0x0,wax0,wax1,wax2,q9,q5,j4]
          ·linarith only[w4,m4,m2,t8,re,av,uk,ue,ie,hk,g0x0,wax0,wax1,wax2,q9,q5,j4,g1]
       ·have vr:=hv q5
        linarith only[w4,w0,w7,m4,m5,m2,t8,t5,hk,g0x0,wax0,wax1,wax2,q9,q5,g9,vr]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q1|q1
    ·linarith only[w0,w7,w1,w9,m4,m5,m2,t8,t5,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,q2,q1]
    ·linarith only[w0,w7,w1,w9,m4,m5,m2,t8,t5,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,q2,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q8⟩
    ·rcases nu with q0|q0
     ·linarith only[w0,w7,w1,w9,m4,m5,m2,t8,t5,av,cm,hk,lmu,xmu,g0x0,y2,y,q2,q1,q0]
     ·linarith only[w0,w3,m4,m5,m2,t8,um,ut,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,q2,q1,q0]
    ·rcases nu with q0|q0
     ·linarith only[w0,w7,w1,w9,m4,m5,m2,t8,t5,av,ue,cm,hk,lmu,xmu,g0x0,y2,y,q8,q0]
     ·rcases h.bucket hg with q5|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩
      ·linarith only[g0x0,q5]
      ·linarith only[w0,w3,m4,m5,m2,t8,ut,uv,ue,hk,rv,xmu2,g0x0,y2,y,q1,q8,q0,j1]
      ·rcases h.vCases with q6|⟨q6,f4,g7,g8,y1,g6⟩
       ·rcases nearDiv53 nuq with j2|⟨j2,f8⟩
        ·linarith only[w0,w3,m4,m5,m2,t8,um,ut,hk,xmu2,y2,y,q1,q8,q0,q5,j1,q6,j2]
        ·rcases h.cash67 with j4|⟨j4,g1⟩
         ·linarith only[h.q.hr,h.q.hK,m4,m2,t8,re,ut,ue,hk,xmu,y2,y,q8,q5,j1,q6,j2,f8,j4]
         ·linarith only[m4,m2,t8,re,av,uk,ue,ie,hk,xmu,y2,y,q8,q5,j1,q6,j2,f8,j4,g1]
       ·have vr:=hv q6
        linarith only[w0,w7,m4,m5,m2,t8,t5,hk,xmu2,y2,y,q1,q8,q0,q5,j1,q6,g6,vr]
      ·linarith only[w0,m4,m5,m2,t8,re,ut,uv,ue,cm,hk,rv,xmu2,y2,y,q1,q8,q0,j1]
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
   ·rcases extra with ⟨q2,j0,j5,j7⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5,_⟩|⟨q2,j0⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases step53 r (511) with q1|q1
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·rcases h.uCases with q0|⟨q0,q4,q9,f0,f5⟩
      ·rcases splitGap53 h.q.hp (by decide) (255) with q5|q5
       ·linarith only[h.q.he.2,q1,q5]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,q5]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,q9]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,j0,j5,j7⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5,_⟩|⟨q2,j0⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,j0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,j0,j5,j7⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5,_⟩|⟨q2,j0⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j7]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,j0,j5,j7⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5⟩|⟨q2,j0,j5,_⟩|⟨q2,j0⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·rcases h.uCases with q0|⟨q0,q4,q9,f0,f5⟩
      ·rcases h.vCases with q5|⟨q5,j1,j9,f3,g5,g9⟩
       ·rcases step53 r (358) with q6|q6
        ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q6]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,j5,q0,q5,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,j5,q0,q5,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,j5,q4,q9]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0,j5,j7,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·linarith only[q2,q1]
     ·rcases extra with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q8,q9]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases step53 p (1653) with q0|q0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,j0,j5,j7,j3,q0]
      ·rcases step53 k (426) with q5|q5
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,j3,q0,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,ut,av,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,j7,j3,q5]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases h.vCases with q0|⟨q0,q4,q9,f0,f5,g2⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j0,j7,j3,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q0,q4]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j0,j7,j3]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j0,j7,j3]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0,j5,j7,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·linarith only[q2,q1]
      ·rcases extra with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q8,q4]
     ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q2,j5,j7,q8]
     ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q2,j7,q8]
     ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,j0,j7,q8]
     ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,j0,j7,q8]
    ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0,j5,j7,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·linarith only[q2,q1]
      ·rcases extra with ⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩|⟨q0,q4,q9,f0⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q8,q4]
     ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q2,j5,j7,q8]
     ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q2,j7,q8]
     ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,j0,j7,q8]
     ·rcases extra with ⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,j0,j7,q8]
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
theorem pay72PriceProofG25663x789:Rules53 .g 1024 ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q7,f6,g3⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q3,q7,f6,g3]
  ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q7,q2,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q3,q7,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,j7]
   ·rcases h.zero66 with q1|q1|q1|q1
    ·linarith only[q2,q1]
    ·linarith only[j0,q1]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q2,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q1,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,j7,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q1,q0]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q2,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q7,j7,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q3,q7,q1,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,j7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q3,q7,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q3,q7,q1,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q3,q7,j5,j7]
   ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q1]
    ·linarith only[q2,q1]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q2,q0]
     ·linarith only[j0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q7,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,j7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q7,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q7,q0]
   ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
    ·linarith only[q2,q1]
    ·linarith only[j0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q7,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,j7,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q7,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q7,q1]
  ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q7,q2,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q3,q7,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q7,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q3,q7,j5,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q7,j7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q7,j7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,q3,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f6⟩|⟨q3,q7,f6⟩|⟨q3,q7⟩
  ·rcases hf with q2|q2
   ·rcases splitGap53 h.q.hp (by decide) (1023) with q1|q1
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uk,cm,hg,ie,lf,q7,q2,q1]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q5|q5
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,ut,lf,q7,q1,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,q7,q1,q0,q5]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lf,q7,q2,q0,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lf,q7,q2,q0,q4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,lf,q7,q2,q0,q4]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q3,q7,q2]
  ·rcases hf with q2|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q3,q7,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q3,q7,q2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,q3,f6]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q3,f6]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q3,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have w0:=h.q.he.2;have w4:=h.q.hc;have w7:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[w4,w0,w7,h.q.ha,m4,m5,m2,t8,t5,ut,av,hg,hs,hL,hX,wax0,wax1,q2]
    ·linarith only[w4,w0,w7,m4,m5,m2,t8,t5,un,uv,hg,hs,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[w4,w0,w7,h.q.ha,m4,m5,m2,t8,t5,ut,av,hg,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[w4,w0,w7,m4,m5,m2,t8,t5,un,uv,hg,hs,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[w4,w0,w7,h.q.ha,m4,m5,m2,t8,t5,ut,av,hg,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[w4,w0,w7,m4,m5,m2,t8,t5,un,uv,hg,hs,wax0,wax1,wax2,wax3,q2]
   ·rcases h.vCases with q2|⟨q2,j0,j5,j7,f7,y6⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[w4,w7,h.bi,m2,t8,t5,un,uk,ue,hk,g0x0,wax0,wax1,wax2,q2,q1]
     ·rcases step53 i (0) with q0|q0
      ·linarith only[w4,w0,h.q.hv.1,m4,m5,m2,t8,t5,ut,hs,g0x0,wax0,wax1,wax2,q1,q0]
      ·linarith only[w4,w0,m4,m5,m2,t8,t5,re,ut,hs,g0x0,wax0,wax1,wax2,q2,q0]
    ·have vr:=hv q2
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[w0,vr,q1]
     ·linarith only[w4,w0,w7,m4,m5,m2,t8,t5,hs,g0x0,wax0,wax1,wax2,q2,y6,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[w0,w7,h.q.ha,m4,m5,m2,t8,t5,ut,av,cm,hs,hL,hX,lmu,g0x0,y,q2]
   ·linarith only[w0,w7,m4,m5,m2,t8,t5,ut,ue,cm,hs,rv,lmu,xmu,g0x0,y,q2]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (460) with q2|q2
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,q2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0,j5,j7,f7⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,j0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
     ·rcases h.vCases with q0|⟨q0,q4,q9,f0,f5,g2⟩
      ·rcases step53 k (853) with q5|q5
       ·rcases step53 a (0) with q6|q6
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j7,q1,q0,q5,q6]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j0,j5,j7,q0,q6]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax1,wax2,j5,j7,q0,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j7,q0,q4,g2]
    ·rcases h.vCases with q1|⟨q1,q8,j3,j8,f9,g0⟩
     ·rcases step53 k (853) with q0|q0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j0,q1,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j7,q1,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q8]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j0,j7]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j0,j7]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0,j5,j7,f7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q2,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,j5,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,y7,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,j0,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,j0,j7]
    ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0,j5,j7,f7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q2,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,j5,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,j0,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,j0,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,j0⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q2,j0]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8,f9⟩|⟨q1,q8,j3,j8,f9⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q1,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,q2,j3,j8]
    ·rcases h.vCases with q0|⟨q0,q4,q9,f0,f5,g2⟩
     ·rcases step53 r (1365) with q5|q5
      ·linarith only[h.q.he.2,h.q.ha,lm,g0x0,q8,q0,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q2,j8,q0,q5]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q8,j8]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q8,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,j0,j5⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q2,j0,j5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x478gen71s0r18 {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q7,f6,g3⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,re,ut,uk,ezr,erz,q3,q7,g3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,hmin,ezr,erz,q3,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,q3,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,q3,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uk,hmin,ez,kz,kwz,q3,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f6⟩|⟨q3,q7,f6⟩|⟨q3,q7⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,uk,hmin,hg,q7,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,q3,q7,q2]
  ·rcases hf with q2|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,q3,q7,q2]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases splitMultiple53 hwke (by decide) (172) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,q3,q7,q2,q0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with q5|q5
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,q0,q5]
      ·rcases step53 k (122) with q6|q6
       ·rcases step53 i (0) with j2|j2
        ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,q3,q2,q5,q6,j2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,q5,j2]
       ·rcases splitMultiple53 h.hd (by decide) (17) with j2|j2
        ·rcases h.vCases with j4|⟨j4,g1,y0,y3,y4,y8⟩
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,q3,q7,q2,q6,j2,j4]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,q3,q7,q2,q5,j4,g1,y8]
        ·rcases step53 k (129) with j4|j4
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,j2,j4]
         ·rcases splitMultiple53 h.hd (by decide) (18) with j6|j6
          ·rcases h.vCases with f1|⟨f1,y9,o6,o7,o8,o0⟩
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,q3,q7,q2,j4,j6,f1]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,q3,q7,q2,j2,f1,y9,o0]
          ·rcases splitGap53 h.q.hp (by decide) (166) with f1|f1
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,j6,f1]
           ·rcases splitMultiple53 h.hd (by decide) (19) with f2|f2
            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,f1,f2]
            ·rcases splitMultiple53 hwke (by decide) (215) with d10x0|d10x0
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,f2,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (20) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,d10x0,d11x0]
              ·rcases splitGap53 h.q.hp (by decide) (184) with d12x0|d12x0
               ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (21) with d13x0|d13x0
                ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,d12x0,d13x0]
                ·rcases step53 k (158) with d14x0|d14x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (22) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q3,q7,q2,d14x0,d15x0]
                  ·rcases step53 k (165) with d16x0|d16x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (23) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,q3,q7,q2,d16x0,d17x0,d18x0]
                     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,q3,q7,q2,d15x0,d18x0,d18x1,d18x5]
                    ·rcases splitGap53 h.q.hp (by decide) (210) with d18x0|d18x0
                     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (24) with d19x0|d19x0
                      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,d18x0,d19x0]
                      ·rcases splitMultiple53 hwke (by decide) (269) with d20x0|d20x0
                       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (25) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,d20x0,d21x0]
                        ·rcases splitGap53 h.q.hp (by decide) (228) with d22x0|d22x0
                         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (26) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,d22x0,d23x0]
                          ·rcases step53 k (194) with d24x0|d24x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d23x0,d24x0]
                           ·rcases splitMultiple53 h.hd (by decide) (27) with d25x0|d25x0
                            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q3,q7,q2,d24x0,d25x0]
                            ·rcases step53 k (201) with d26x0|d26x0
                             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (28) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q3,q7,q2,d26x0,d27x0]
                              ·rcases splitGap53 h.q.hp (by decide) (254) with d28x0|d28x0
                               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,d27x0,d28x0]
                               ·rcases splitMultiple53 h.hd (by decide) (29) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,d28x0,d29x0]
                                ·rcases splitMultiple53 hwke (by decide) (323) with d30x0|d30x0
                                 ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,d29x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (30) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,d30x0,d31x0]
                                  ·rcases splitGap53 h.q.hp (by decide) (272) with d32x0|d32x0
                                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d31x0,d32x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (31) with d33x0|d33x0
                                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q7,q2,d32x0,d33x0]
                                    ·rcases step53 k (230) with d34x0|d34x0
                                     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d33x0,d34x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (32) with d35x0|d35x0
                                      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q3,q7,q2,d34x0,d35x0]
                                      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q7,q2,d35x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hmin,q3,q7,q2,q1]
  ·rcases id hp with q2|⟨q2,j0⟩|q2
   ·linarith only[hmin,q3,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,q3,f6,j0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,f6,q2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,q3,f6]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,hmin,gr,her,hw,q3,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.q.he.2;have w1:=h.q.hv.1;have w4:=h.q.hc;have w7:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[w4,w0,w7,w1,h.q.ha,m4,m5,m2,ut,av,hmin,hg,hk,hL,wax0,wax1,q2]
    ·linarith only[w4,w0,w7,m4,m5,m2,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[w4,w0,w7,w1,h.q.ha,m4,m5,m2,ut,av,hmin,hg,hk,wax0,wax1,wax3,q2]
    ·linarith only[w4,w0,w7,h.q.hv.2,m4,m5,m2,ut,uv,hmin,hg,hk,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[w4,w0,w7,w1,h.q.ha,m4,m5,m2,ut,av,hmin,hg,hk,lmu,wax0,wax3,q2]
    ·linarith only[w4,w0,w7,m4,m5,m2,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,q2]
   ·linarith only[w4,w7,m4,m5,m2,re,ut,ur,ue,hmin,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[w0,w7,w1,h.q.ha,m4,m5,m2,ut,av,cm,hmin,hk,hL,lmu,g0x0,y,q2]
   ·linarith only[w0,w7,m4,m5,m2,ut,uv,ue,cm,hmin,hk,rv,lmu,g0x0,y,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q2|⟨q2,j0,j5,j7,f7⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax1,j0,j5]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q2|⟨q2,j0,j5,j7,f7⟩
    ·rcases splitMultiple53 hgap (by decide) (38) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,hmin,hg,ie,high.eq,wax0,wax2,q2,q1]
     ·rcases splitMultiple53 h.hd (by decide) (16) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax2,q2,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax2,j0,j5]
   ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0,j5,j7,f7⟩
    ·rcases h.vCases with q1|⟨q1,q8,j3,j8,f9,g0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,hmin,lm,high.w5,g0x0,wax0,wax1,wax2,q2,q1,q0]
      ·rcases h.cash67 with q5|⟨q5,j1⟩
       ·linarith only[q2,q5]
       ·rcases splitMultiple53 hgre (by decide) (1) with q6|q6
        ·rcases step53 e (0) with j2|j2
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q0,j2]
         ·rcases h.uCases with j4|⟨j4,g1,y0,y3,y4⟩
          ·rcases step53 p (1682) with j6|j6
           ·rcases step53 w (341) with f1|f1
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,yn,ya,hmin,hg,high.eq,wax0,wax1,wax2,q1,j1,j4,j6,f1]
            ·rcases splitMultiple53 h.hd (by decide) (16) with f2|f2
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j4,f1,f2]
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,q6,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,q6,j2,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d14x0]
                  ·rcases step53 k (253) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,q6,j2,j4,j6,d14x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j4,j6,d15x0,d16x0]
                    ·rcases splitMultiple53 hkpe (by decide) (67) with d17x0|d17x0
                     ·linarith only[high.eq,g0x0,wax0,q6,j2,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j4,j6,d17x0,d18x0]
                      ·rcases splitMultiple53 hrp (by decide) (-57) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                        ·linarith only[high.eq,g0x0,wax0,q6,j2,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                         ·linarith only[h.q.he.2,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases step53 k (293) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,q6,j2,j4,j6,d21x0,d22x0]
                          ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j4,j6,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                            ·linarith only[high.eq,g0x0,wax0,q6,j2,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j4,j6,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (64) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j2,j4,j6,d25x0,d26x0]
                              ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                               ·linarith only[high.eq,g0x0,wax0,q6,j2,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                                ·linarith only[h.q.he.2,wax0,d26x0,d27x0,d28x0]
                                ·rcases step53 w (533) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,q1,j1,j4,j6,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (25) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j4,j6,d29x0,d30x0]
                                  ·rcases splitMultiple53 hkpe (by decide) (87) with d31x0|d31x0
                                   ·linarith only[high.eq,g0x0,wax0,q6,j2,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (26) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j4,j6,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (90) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,q6,j2,d32x0,d33x0]
                                     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,q6,j2,j4,j6,d33x0]
                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j2,j4,j6,d18x0,d19x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j2,j4,j6,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j2,j4,j6,f2,d10x0]
           ·rcases step53 w (341) with f1|f1
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hmin,hg,high.eq,wax0,wax1,wax2,q1,q0,j4,f1]
            ·rcases splitMultiple53 h.hd (by decide) (16) with f2|f2
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j4,f1,f2]
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,q6,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,q6,j2,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d14x0]
                  ·rcases step53 p (2002) with d15x0|d15x0
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q6,j2,j4,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j4,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,q6,j2,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j4,d15x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,q6,j2,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,wax0,d20x0,d21x0,d22x0]
                          ·rcases step53 k (293) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,q6,j2,j4,d15x0,d22x0,d23x0]
                           ·rcases splitMultiple53 h.hd (by decide) (22) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j4,d15x0,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (77) with d25x0|d25x0
                             ·linarith only[high.eq,g0x0,wax0,q6,j2,d24x0,d25x0]
                             ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j4,d15x0,d25x0,d26x0]
                              ·rcases splitMultiple53 hgap (by decide) (64) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j2,j4,d15x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hkpe (by decide) (81) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,q6,j2,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                                 ·linarith only[h.q.he.2,wax0,d27x0,d28x0,d29x0]
                                 ·rcases step53 w (533) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,q1,j1,j4,d15x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j4,d15x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 hkpe (by decide) (87) with d32x0|d32x0
                                    ·linarith only[high.eq,g0x0,wax0,q6,j2,d31x0,d32x0]
                                    ·rcases splitMultiple53 h.hd (by decide) (26) with d33x0|d33x0
                                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j4,d15x0,d32x0,d33x0]
                                     ·rcases splitMultiple53 hkpe (by decide) (90) with d34x0|d34x0
                                      ·linarith only[high.eq,g0x0,wax0,q6,j2,d33x0,d34x0]
                                      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,q6,j2,j4,d15x0,d34x0]
                        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j2,j4,d15x0,d19x0,d20x0]
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q6,j2,j4,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j4,d16x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,q6,j2,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,q0,j4,d18x0,d19x0]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,q6,j2,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,wax0,d20x0,d21x0,d22x0]
                          ·rcases step53 p (2322) with d23x0|d23x0
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q6,j2,j4,d22x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j4,d23x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·linarith only[high.eq,g0x0,wax0,q6,j2,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j4,d23x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j2,j4,d23x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·linarith only[high.eq,g0x0,wax0,q6,j2,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·linarith only[h.q.he.2,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,q1,j1,j4,d23x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,j4,d23x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,q6,j2,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,j1,j4,d23x0,d33x0,d34x0]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·linarith only[high.eq,g0x0,wax0,q6,j2,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j1,q6,j2,j4,d23x0,d35x0]
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q6,j2,j4,d22x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j4,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·linarith only[high.eq,g0x0,wax0,q6,j2,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,q0,j4,d26x0,d27x0]
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j2,j4,d27x0,d28x0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·linarith only[high.eq,g0x0,wax0,q6,j2,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·linarith only[h.q.he.2,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,q1,q0,j4,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j4,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,q6,j2,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,q0,j4,d33x0,d34x0]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·linarith only[high.eq,g0x0,wax0,q6,j2,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q6,j2,j4,d35x0]
                        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j2,j4,d19x0,d20x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j2,j4,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax0,wax1,wax2,q1,q0,j2,j4,f2,d10x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,um,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,y0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q6]
     ·linarith only[q2,f9]
    ·rcases h.vCases with q1|⟨q1,q8,j3,j8,f9,g0⟩
     ·rcases step53 e (0) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,j0,q0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,q2,j5,q1,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q8,g0]
    ·rcases h.vCases with q1|⟨q1,q8,j3,j8,f9,g0⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with q0|q0
      ·rcases step53 p (828) with q5|q5
       ·rcases step53 k (213) with q6|q6
        ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,j0,q1,q6]
        ·rcases splitMultiple53 h.hd (by decide) (16) with j2|j2
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,j7,q1,q5,q6,j2]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,q2,j0,j7,q1,q5,j2]
       ·rcases step53 e (0) with q6|q6
        ·linarith only[h.q.hi,j0,q1,q6]
        ·rcases step53 w (341) with j2|j2
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,hg,high.eq,wax0,wax1,wax2,q2,q1,j2]
         ·rcases splitMultiple53 h.hd (by decide) (16) with j4|j4
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,j2,j4]
          ·rcases splitMultiple53 hrp (by decide) (-46) with j6|j6
           ·rcases splitMultiple53 h.hd (by decide) (17) with f1|f1
            ·linarith only[high.eq,g0x0,q0,j6,f1]
            ·rcases splitMultiple53 hrp (by decide) (-49) with f2|f2
             ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
              ·linarith only[high.eq,g0x0,wax0,q0,q6,f2,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
               ·linarith only[h.q.he.2,high.eq,wax0,f2,d10x0,d11x0]
               ·rcases step53 k (253) with d12x0|d12x0
                ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j0,q1,d11x0,d12x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q1,d12x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (67) with d14x0|d14x0
                  ·linarith only[high.eq,g0x0,wax0,q0,q6,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,q2,q1,d14x0,d15x0]
                   ·rcases splitMultiple53 hrp (by decide) (-57) with d16x0|d16x0
                    ·rcases splitMultiple53 hkpe (by decide) (71) with d17x0|d17x0
                     ·linarith only[high.eq,g0x0,wax0,q0,q6,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                      ·linarith only[h.q.he.2,high.eq,wax0,d16x0,d17x0,d18x0]
                      ·rcases step53 k (293) with d19x0|d19x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j0,q1,d18x0,d19x0]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q1,d19x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (77) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,q0,q6,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,q2,q1,d21x0,d22x0]
                          ·rcases splitMultiple53 hgap (by decide) (64) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q6,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (81) with d24x0|d24x0
                            ·linarith only[high.eq,g0x0,wax0,q0,q6,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                             ·linarith only[h.q.he.2,wax0,d23x0,d24x0,d25x0]
                             ·rcases step53 w (533) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,q2,q1,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,d26x0,d27x0]
                               ·rcases splitMultiple53 hkpe (by decide) (87) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,q0,q6,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,q2,q1,d28x0,d29x0]
                                 ·rcases splitMultiple53 hkpe (by decide) (90) with d30x0|d30x0
                                  ·linarith only[high.eq,g0x0,wax0,q0,q6,d29x0,d30x0]
                                  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q0,q6,d30x0]
                    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q6,d15x0,d16x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q6,f1,f2]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,q2,q1,q6,j4,j6]
      ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,j0,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q8]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j0,j5]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j0,j5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7⟩|⟨q2,j0,j5,j7,f7⟩|⟨q2,j0,j5,j7,f7⟩
     ·rcases h.vCases with q1|⟨q1,q8,j3,j8,f9,g0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,wax0,y7,q2,q1,q0]
       ·rcases h.cash67 with q5|⟨q5,j1⟩
        ·linarith only[q2,q5]
        ·rcases splitMultiple53 hgre (by decide) (1) with q6|q6
         ·rcases step53 e (0) with j2|j2
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q0,j2]
          ·rcases h.uCases with j4|⟨j4,g1,y0,y3,y4⟩
           ·rcases step53 w (341) with j6|j6
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hmin,hg,high.eq,wax0,y7,q1,q0,j4,j6]
            ·rcases splitMultiple53 h.hd (by decide) (16) with f1|f1
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j4,j6,f1]
             ·rcases splitMultiple53 hkpe (by decide) (74) with f2|f2
              ·linarith only[high.eq,g0x0,wax0,q6,j2,f1,f2]
              ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
               ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j4,f2,d10x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d11x0|d11x0
                ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
                 ·linarith only[high.eq,g0x0,q6,d11x0,d12x0]
                 ·rcases step53 w (405) with d13x0|d13x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,y7,q1,q0,j4,d12x0,d13x0]
                  ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j4,d13x0,d14x0]
                   ·rcases splitMultiple53 hrp (by decide) (-54) with d15x0|d15x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                     ·linarith only[high.eq,g0x0,q6,d15x0,d16x0]
                     ·rcases splitMultiple53 hkpe (by decide) (91) with d17x0|d17x0
                      ·linarith only[high.eq,g0x0,wax0,q6,j2,d16x0,d17x0]
                      ·rcases splitMultiple53 hgap (by decide) (56) with d18x0|d18x0
                       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j4,d17x0,d18x0]
                       ·rcases splitMultiple53 h.hd (by decide) (21) with d19x0|d19x0
                        ·linarith only[high.eq,g0x0,q6,d18x0,d19x0]
                        ·rcases step53 k (381) with d20x0|d20x0
                         ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q6,j2,j4,d19x0,d20x0]
                         ·rcases splitMultiple53 h.hd (by decide) (22) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,eq7,y7,q1,q0,j4,d20x0,d21x0]
                          ·rcases splitMultiple53 hkpe (by decide) (100) with d22x0|d22x0
                           ·linarith only[high.eq,g0x0,wax0,q6,j2,d21x0,d22x0]
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d23x0|d23x0
                            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,y7,q1,q0,j4,d22x0,d23x0]
                            ·rcases splitMultiple53 hgap (by decide) (64) with d24x0|d24x0
                             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j2,j4,d23x0,d24x0]
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                              ·linarith only[high.eq,g0x0,q6,d24x0,d25x0]
                              ·rcases step53 k (433) with d26x0|d26x0
                               ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q6,j2,j4,d25x0,d26x0]
                               ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,eq7,y7,q1,q0,j4,d26x0,d27x0]
                                ·rcases splitMultiple53 hkpe (by decide) (113) with d28x0|d28x0
                                 ·linarith only[high.eq,g0x0,wax0,q6,j2,d27x0,d28x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,y7,q1,q0,j4,d28x0,d29x0]
                                  ·rcases splitMultiple53 hgap (by decide) (72) with d30x0|d30x0
                                   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j2,j4,d29x0,d30x0]
                                   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q6,j2,j4,d30x0]
                    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax0,y7,q1,q0,j2,j4,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j2,j4,d10x0,d11x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,hmin,lm,high.eq,g0x0,wax0,y7,q1,q0,y0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,high.eq,high.w2,g0x0,wax0,y7,q0,q6]
      ·linarith only[q2,f9]
     ·rcases h.vCases with q1|⟨q1,q8,j3,j8,f9,g0⟩
      ·rcases step53 e (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,q2,j0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,y7,q2,j5,q1,q0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,wax0,y7,q1,q8,g0]
     ·rcases h.vCases with q1|⟨q1,q8,j3,j8,f9,g0⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with q0|q0
       ·rcases step53 p (2108) with q5|q5
        ·rcases step53 k (277) with q6|q6
         ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,j0,q1,q6]
         ·rcases splitMultiple53 h.hd (by decide) (16) with j2|j2
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,j7,q1,q5,q6,j2]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,y7,q2,j0,j7,q1,q5,j2]
        ·rcases step53 e (0) with q6|q6
         ·linarith only[h.q.hi,j0,q1,q6]
         ·rcases step53 k (277) with j2|j2
          ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,j0,q1,j2]
          ·rcases splitMultiple53 h.hd (by decide) (16) with j4|j4
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,q1,j2,j4]
           ·rcases splitMultiple53 hkpe (by decide) (74) with j6|j6
            ·linarith only[high.eq,g0x0,wax0,q0,q6,j4,j6]
            ·rcases splitMultiple53 h.hd (by decide) (17) with f1|f1
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,j6,f1]
             ·rcases splitMultiple53 hrp (by decide) (-49) with f2|f2
              ·rcases splitMultiple53 h.hd (by decide) (18) with d10x0|d10x0
               ·linarith only[high.eq,g0x0,q0,f2,d10x0]
               ·rcases step53 w (405) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,y7,q2,q1,d10x0,d11x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d12x0|d12x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,d11x0,d12x0]
                 ·rcases splitMultiple53 hrp (by decide) (-54) with d13x0|d13x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d14x0|d14x0
                   ·linarith only[high.eq,g0x0,q0,d13x0,d14x0]
                   ·rcases splitMultiple53 hkpe (by decide) (91) with d15x0|d15x0
                    ·linarith only[high.eq,g0x0,wax0,q0,q6,d14x0,d15x0]
                    ·rcases splitMultiple53 hgap (by decide) (56) with d16x0|d16x0
                     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,d15x0,d16x0]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                      ·linarith only[high.eq,g0x0,q0,d16x0,d17x0]
                      ·rcases step53 k (381) with d18x0|d18x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j0,q1,d17x0,d18x0]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,q1,d18x0,d19x0]
                        ·rcases splitMultiple53 hkpe (by decide) (100) with d20x0|d20x0
                         ·linarith only[high.eq,g0x0,wax0,q0,q6,d19x0,d20x0]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,q2,q1,d20x0,d21x0]
                          ·rcases splitMultiple53 hgap (by decide) (64) with d22x0|d22x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q6,d21x0,d22x0]
                           ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                            ·linarith only[high.eq,g0x0,q0,d22x0,d23x0]
                            ·rcases step53 k (433) with d24x0|d24x0
                             ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j0,q1,d23x0,d24x0]
                             ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,q1,d24x0,d25x0]
                              ·rcases splitMultiple53 hkpe (by decide) (113) with d26x0|d26x0
                               ·linarith only[high.eq,g0x0,wax0,q0,q6,d25x0,d26x0]
                               ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,q2,q1,d26x0,d27x0]
                                ·rcases splitMultiple53 hgap (by decide) (72) with d28x0|d28x0
                                 ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q6,d27x0,d28x0]
                                 ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q0,q6,d28x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,y7,q2,q1,q6,d12x0,d13x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q6,f1,f2]
       ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,j0,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,q2,j0,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,q2,j0,j5]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,j0⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,la,high.eq,g0x0,g0x1,y,q2,j0]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8⟩|⟨q1,q8,j3,j8,f9⟩|⟨q1,q8,j3,j8,f9⟩
    ·rcases h.vCases with q0|⟨q0,q4,q9,f0,f5,g2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,g0x1,y,q2,q1,q0,q5]
      ·rcases h.cash67 with q6|⟨q6,f4⟩
       ·linarith only[q1,q6]
       ·rcases step53 r (341) with j2|j2
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,av,hmin,lm,high.w2,g0x0,g0x1,y,q2,q5,j2]
        ·rcases splitMultiple53 h.hd (by decide) (16) with j4|j4
         ·rcases h.uCases with j6|⟨j6,o9,o1,t0,t1⟩
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j2,j4,j6]
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,hmin,lm,high.w5,g0x0,g0x1,y,q2,q0,q5,o1]
         ·rcases splitMultiple53 hgre (by decide) (1) with j6|j6
          ·rcases step53 e (0) with f1|f1
           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q5,j4,f1]
           ·rcases h.uCases with f2|⟨f2,t2,o2,t3,t4⟩
            ·rcases step53 k (385) with d10x0|d10x0
             ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j4,j6,f1,f2,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,q5,j6,f1,f2,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,f1,f2,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
                ·linarith only[high.eq,g0x0,j6,d12x0,d13x0]
                ·rcases splitMultiple53 hgap (by decide) (101) with d14x0|d14x0
                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,f1,f2,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                  ·linarith only[high.eq,g0x0,j6,d14x0,d15x0]
                  ·rcases step53 p (1042) with d16x0|d16x0
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j6,f1,f2,d15x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,f4,j6,f1,f2,d16x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,q2,j6,f1,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,f2,d16x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,f1,f2,d16x0,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,j6,d21x0,d22x0]
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j6,f1,f2,d16x0,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,f4,j6,f1,f2,d16x0,d23x0,d24x0]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,q2,j6,f1,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,f2,d16x0,d25x0,d26x0]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·linarith only[high.eq,g0x0,j6,d27x0,d28x0]
                               ·rcases step53 k (589) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j6,f1,f2,d16x0,d28x0,d29x0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,f4,j6,f1,f2,d16x0,d29x0,d30x0]
                                 ·rcases splitMultiple53 hrp (by decide) (-145) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (27) with d32x0|d32x0
                                   ·linarith only[high.eq,g0x0,j6,d31x0,d32x0]
                                   ·rcases splitMultiple53 hrp (by decide) (-150) with d33x0|d33x0
                                    ·rcases splitMultiple53 h.hd (by decide) (28) with d34x0|d34x0
                                     ·linarith only[high.eq,g0x0,j6,d33x0,d34x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j6,f1,f2,d16x0,d34x0]
                                    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,f1,f2,d16x0,d32x0,d33x0]
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,f1,f2,d16x0,d30x0,d31x0]
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,f1,f2,d16x0,d26x0,d27x0]
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j6,f1,f2,d15x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,q5,j6,f1,f2,d17x0,d18x0]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,q2,j6,f1,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,f2,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,f1,f2,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,j6,d21x0,d22x0]
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j6,f1,f2,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,q5,j6,f1,f2,d23x0,d24x0]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,q2,j6,f1,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,f2,d25x0,d26x0]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·linarith only[high.eq,g0x0,j6,d27x0,d28x0]
                               ·rcases step53 p (1362) with d29x0|d29x0
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j6,f1,f2,d28x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,f4,j6,f1,f2,d29x0,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·linarith only[high.eq,g0x0,j6,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·linarith only[high.eq,g0x0,j6,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j6,f1,f2,d29x0,d35x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,f1,f2,d29x0,d33x0,d34x0]
                                   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,f1,f2,d29x0,d31x0,d32x0]
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j6,f1,f2,d28x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,q5,j6,f1,f2,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·linarith only[high.eq,g0x0,j6,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·linarith only[high.eq,g0x0,j6,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j6,f1,f2,d35x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,f1,f2,d33x0,d34x0]
                                   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,f1,f2,d31x0,d32x0]
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,f1,f2,d26x0,d27x0]
            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j4,o2]
          ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j4,j6]
     ·linarith only[q1,f5]
    ·rcases h.vCases with q0|⟨q0,q4,q9,f0,f5,g2⟩
     ·rcases splitMultiple53 hrp (by decide) (-86) with q5|q5
      ·rcases splitMultiple53 hkpe (by decide) (91) with q6|q6
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,q2,q1,q5,q6]
       ·rcases splitMultiple53 hrp (by decide) (-87) with j2|j2
        ·rcases splitMultiple53 hkpe (by decide) (92) with j4|j4
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q2,q8,j2,j4]
         ·rcases splitMultiple53 hrp (by decide) (-88) with j6|j6
          ·rcases splitMultiple53 h.hd (by decide) (16) with f1|f1
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,j6,f1]
           ·rcases step53 e (0) with f2|f2
            ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q2,q1,q8,f1,f2]
            ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,j3,q0,f1,f2]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,q8,j3,q0,j4,j6]
        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,q8,j3,q0,q6,j2]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,q2,q1,q8,j3,q0,q5]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q4,g2]
    ·rcases h.vCases with q0|⟨q0,q4,q9,f0,f5,g2⟩
     ·rcases step53 r (341) with q5|q5
      ·linarith only[h.q.he.2,h.q.ha,hmin,lm,g0x0,q8,q0,q5]
      ·rcases splitMultiple53 h.hd (by decide) (16) with q6|q6
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,q5,q6]
       ·rcases splitMultiple53 hgre (by decide) (1) with j2|j2
        ·rcases step53 p (428) with j4|j4
         ·rcases step53 k (385) with j6|j6
          ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q8,q0,q6,j6]
          ·rcases splitMultiple53 h.hd (by decide) (17) with f1|f1
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,j8,q0,j4,j6,f1]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,j8,q0,j4,f1]
         ·rcases step53 e (0) with j6|j6
          ·linarith only[h.q.hi,q8,q0,j6]
          ·rcases step53 k (385) with f1|f1
           ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q8,q0,q6,f1]
           ·rcases splitMultiple53 h.hd (by decide) (17) with f2|f2
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,j2,j6,f1,f2]
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j6,f2,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
              ·linarith only[high.eq,g0x0,j2,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (101) with d12x0|d12x0
               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j6,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                ·linarith only[high.eq,g0x0,j2,d12x0,d13x0]
                ·rcases step53 k (453) with d14x0|d14x0
                 ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q8,q0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,j2,j6,d14x0,d15x0]
                  ·rcases splitMultiple53 hkpe (by decide) (119) with d16x0|d16x0
                   ·linarith only[high.eq,g0x0,q2,j2,j6,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,d16x0,d17x0]
                    ·rcases splitMultiple53 hgap (by decide) (117) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j6,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,j2,d18x0,d19x0]
                      ·rcases step53 k (521) with d20x0|d20x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q8,q0,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,j2,j6,d20x0,d21x0]
                        ·rcases splitMultiple53 hkpe (by decide) (136) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,q2,j2,j6,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,d22x0,d23x0]
                          ·rcases splitMultiple53 hrp (by decide) (-134) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,j2,d24x0,d25x0]
                            ·rcases step53 k (589) with d26x0|d26x0
                             ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q8,q0,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,j2,j6,d26x0,d27x0]
                              ·rcases splitMultiple53 hrp (by decide) (-145) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                                ·linarith only[high.eq,g0x0,j2,d28x0,d29x0]
                                ·rcases splitMultiple53 hrp (by decide) (-150) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with d31x0|d31x0
                                  ·linarith only[high.eq,g0x0,j2,d30x0,d31x0]
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j2,j6,d31x0]
                                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j6,d29x0,d30x0]
                               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j6,d27x0,d28x0]
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j6,d23x0,d24x0]
        ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q8,j2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,q2,q1,q8,j3]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,q2,q1,q8,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,j0,j5⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,cm,hmin,la,high.eq,g0x0,y,q2]
   ·rcases h.vCases with q1|⟨q1,q8,j3,j8,f9,g0⟩
    ·rcases h.uCases with q0|⟨q0,q4,q9,f0,f5⟩
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,cm,hmin,lm,la,high.eq,g0x0,y,q2,j0,q1,q0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,cm,hmin,high.eq,g0x0,y,q2,j0,q4,q9]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,y,q2,j0,q1,q8,g0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
