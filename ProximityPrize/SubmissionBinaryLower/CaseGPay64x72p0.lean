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
theorem payCase72x64x261r11:MixRules62 .aux 64 ⟨40000003000,40000003000,-30161760924,6559831157,33440169243,-40000000000,5402911282,0,12454048067,23051784718,1942154021,9974631937,-30375179154,6663835798,1963134678,1050814468,301178641⟩ 1110639298:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f6,g3⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q8,f6,g3,j9]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q8,f6,g3,j9,f5]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,um,ut,erz,az,q3,q8,q4,q0]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,av,ur,erz,az,q3,q8,q4,q6,q7]
    ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,av,ezr,erz,az,q3,q8,q4,q0,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q4,q0,q7]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q7,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q3,q8,q4,q1,j6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ez,ezr,hz.hw,q3,q8,q4,q1,j3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,q5]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q7,q5]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q3,q8,q4,q1,j6,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q3,q8,q4,q1,j6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,q3,q8,q4,q5,j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,q3,q8,q4,j1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q8,q4,q1,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,q3,q8,q4,q1,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,hz.hw,q3,q8,q4,j6,q5]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.pay.pole.1,re,ut,ez,ezr,q3,q8,q4,j6,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,q3,q8,q4,j1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,hz.hw,q3,q8,q4,j6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,hz.hw,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,q3,q8,q4,q1,j1]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.pay.pole.1,re,ut,ez,ezr,q3,q8,q4,j6,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,q3,q8,q4,j1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,hz.hw,q3,q8,q4,j6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,hz.hw,q3,q8,q4,q1,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q3,q8,q4,q1,j3,j6]
     ·rcases h.neg hz with q5|⟨q5,j0⟩
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q1,j6,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q3,q8,q4,q1,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.pay.pole.1,re,ut,ez,ezr,q3,q8,q4,j6,f3,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q3,q8,q4,q1,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,q8,q4,q1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q3,q8,q4,q1,j6,j1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,ez,ezr,q3,q8,q4,j6,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q3,q8,q4,q1,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,q8,q4,q1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.pay.pole.1,re,ut,ez,ezr,q3,q8,q4,j6,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q3,q8,q4,q1,j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,hz.hw,q3,q8,q4,q1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q1,q9]
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q8,q4,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,q3,q8,q4,q5,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,h.pay.pole.1,ut,ezr,q3,q8,q4,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,q3,q8,q4,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,q3,q8,q4,q5,j1]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q7,q5]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q1,j6,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q3,q8,q4,q1,j6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,ez,ezr,q3,q8,q4,j6,j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,q3,q8,q4,j1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q8,q4,q1,j6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q1,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,re,ut,hz.hw,q3,q8,q4,q1,j6,q5]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.pay.pole.1,re,ut,ez,ezr,q3,q8,q4,j6,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,q3,q8,q4,j1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,re,ut,hz.hw,q3,q8,q4,q1,j6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,hz.hw,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q1,j1]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.pay.pole.1,re,ut,ez,ezr,q3,q8,q4,j6,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q8,q4,q1,j6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q1,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q1,j1]
   ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.pos,um,ut,erz,az,q3,q8,q4,j2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.floor,av,ezr,erz,q3,q8,q4,j2,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.pole.1,re,ut,av,erz,q3,q8,q4,j2,q0]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q4,j2⟩
   ·rcases mix with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q1]
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,ut,erz,q3,q8,q2,q6,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6,f8⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,ur,erz,az,q3,q8,q2,j2,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6,f8⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.oddLimit,av,yn,erz,q3,q8,q4,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
   ·rcases mix with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,re,ut,av,erz,q3,q8,q2,q6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q0|⟨q0,q6,j4⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
     ·linarith only[h.q.hv.1,ez,kwz,q3,q1]
     ·rcases h.neg hz with q5|⟨q5,j0⟩
      ·rcases h.vCases with j1|⟨j1,f3,g0,g6,y0,g7⟩
       ·rcases h.zeros60 with ⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2,f9,g1⟩|⟨q9,f2,f9,g1⟩|⟨q9,f2,f9,g1⟩|⟨q9,f2,f9,g1⟩|⟨q9,f2,f9,g1⟩
        ·linarith only[q0,q9]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j8|j8
         ·rcases step53 r (16) with f1|f1
          ·linarith only[h.q.hc,h.q.hL,h.q.hK,h.cz,h.pay.pos,ut,q3,q8,q4,j2,q0,q1,q5,j1,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,ay,ez,q8,q2,q4,j2,q0,f2,j8,f1]
         ·rcases step53 w (0) with f1|f1
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,q8,q2,q4,j2,q0,q1,j1,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,q3,q8,q4,j2,q0,f1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,q3,q8,q4,j2,q0,j1,f2,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,ut,ez,q3,q8,q4,j2,q0,j1,f2,f9,g1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,q3,q8,q4,j2,q0,j1,f2,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,ez,q3,q8,q4,j2,q0,f2,f9,g1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,ez,q3,q8,q4,j2,q0,f2,f9,g1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j1
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,q3,q8,q4,j2,q5,j1,g6,g7,ve]
      ·rcases h.vCases with j1|⟨j1,f3,g0,g6,y0,g7⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,kwz,q8,q2,q4,j2,q0,q1,q5,j1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j1
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,q3,q8,q4,j2,j0,j1,g7,ve]
    ·rcases h.uCases with q1|⟨q1,q7,j3,j6,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q5|q5
      ·linarith only[h.q.hv.1,ez,kwz,q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,q8,q2,q4,j2,q0,q6,q1,q5]
     ·rcases h.cash67 with q5|⟨q5,j0⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,uk,kwz,q3,q8,q4,j2,q0,q6,q1,j3,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,ut,uv,uk,ez,kwz,q3,q8,q4,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kwz,q8,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f6⟩|⟨q3,q8,f6⟩|⟨q3,q8⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·rcases step53 p (2509) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q5|q5
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,q8,q2,q6,q1,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,q8,q2,q6,q5]
     ·rcases h.uCases with q5|⟨q5,j0,j5,j7,g8⟩
      ·rcases h.fix with j1|⟨j1,f3,g0⟩
       ·rcases step53 w (-646) with q9|q9
        ·rcases h.bucket hg with j8|⟨j8,f4⟩|⟨j8,f4⟩|⟨j8,f4⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f1|f1
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hK,h.cz,ie,lf,q8,q2,q6,q5,j1,j8,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,hg,lf,q8,q2,q6,q5,j1,q9,f1]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,lf,q8,q2,q6,q5,j8,f4]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,lf,q8,q2,q6,q5,j8,f4]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,lf,q8,q2,q6,q5,j8,f4]
        ·rcases h.vCases with j8|⟨j8,f4,y1,o1,y6,o2⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f1|f1
          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,cm,q8,q2,q6,q1,q5,q9,j8,f1]
          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,cm,hg,q8,q2,q6,q1,q5,j8,f1]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uk,cm,hg,lf,q8,q2,q6,q5,j8,f4]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hK,h.cz,cm,hg,q8,q2,q6,q1,q5,j1,f3,g0]
      ·rcases h.fix with j1|⟨j1,f3,g0⟩
       ·linarith only[j0,j1]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,um,uk,cm,hg,q8,q2,q6,q1,j0,j5,f3,g0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,cm,hg,ie,q8,q2,q0,j4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,q2,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,q2,j4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q3,q8,q2,j4,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,q2,j4,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,q3,q8,q2,q0,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,ie,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q2,q0,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q6]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,cm,hg,ie,q3,f6,q4,j4,q1]
     ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,gr,her,q3,f6,q4,j4,q1]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q6]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,um,ut,uv,av,cm,gr,her,hw,f6,q2,q6]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,um,ut,uv,av,cm,gr,her,hw,q3,f6,q4]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,um,ut,uv,av,cm,gr,her,hw,q3,q8,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pole.1;have t3:=h.pay.pos;have t5:=h.q.he.2;have t6:=h.q.hv.1;have t7:=h.q.hv.2;have t8:=h.q.hc;have w0:=h.q.hi;have w3:=h.q.ha;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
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
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,hL,hX,wax1,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,q0,q7,j3,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,q0,q7,j3,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,q0,q1,q7,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0,q7]
      ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,wax0,wax1,q0,q7,j3,j6]
      ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,wax0,wax1,q0,q7,j3,j6]
      ·linarith only[t8,t5,w9,m0,w7,t3,un,ut,uv,hg,ie,hk,wax0,wax1,q0,q1,q7,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,hL,hX,wax1,q2,q5,j0]
       ·linarith only[t8,t5,w0,t6,w9,m0,w7,t3,t0,un,av,hg,hk,wax0,wax1,q1,j0,j5,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,q1,j0,j5,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,q1,q5,j0,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,hL,hX,wax1,q2,q5,j0]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax1,q1,j0,j5,j7]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax1,q1,j0,j5,j7]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax1,q1,q5,j0,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,q0,q1,j0,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax1,q0,q1,j0,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax1,wax2,wax3,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,wax3,q0,j3,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax3,q0,q1,q7,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w9,m0,w7,t3,t0,un,av,hg,hk,wax1,wax2,wax3,q2,q1,q7]
      ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0,j6]
      ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0,j3,j6]
      ·linarith only[t8,t5,w9,m0,w7,t3,un,ut,uv,hg,ie,hk,wax0,wax3,q0,q1,q7,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j0]
       ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,wax3,q1,j5,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax3,q1,q5,j0,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,j0]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,j7]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax1,wax3,q1,j5,j7]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax3,q1,q5,j0,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax3,q0,q1,j0,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax3,q0,q1,j0,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax1,wax2,wax3,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax3,q0,q1,q7,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax1,wax2,wax3,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[t8,t5,t7,w9,m0,w7,t3,t0,ut,uv,hg,hk,wax0,wax3,q0,q1,q7,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j0]
       ·linarith only[t8,t5,w9,m0,w7,t3,t0,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,wax2,wax3,q1,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax3,q1,q5,j0,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,j0]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax1,wax2,wax3,q2,q5,j7]
       ·rcases splitGap53 h.q.hp (by decide) (15) with j1|j1
        ·rcases step53 k (9) with q9|q9
         ·linarith only[t6,t7,w9,m0,hk,q2,q0,q9]
         ·rcases h.cash67 with j8|⟨j8,f4⟩
          ·linarith only[t8,t5,w7,t3,ut,ie,hk,g0x0,wax1,wax2,wax3,q2,q0,j7,j1,q9,j8]
          ·linarith only[t8,t5,t7,w7,t3,av,hk,g0x0,wax1,wax2,wax3,q2,q0,j7,j1,q9,j8,f4]
        ·rcases step53 k (10) with q9|q9
         ·linarith only[t8,t6,w9,m0,w7,t3,um,ut,ie,hk,g0x0,wax1,wax2,wax3,j7,j1,q9]
         ·rcases h.fix with j8|⟨j8,f4,y1⟩
          ·linarith only[t8,w0,w9,m0,w7,t3,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,j7,j1,j8]
          ·linarith only[t8,h.q.he.1,w0,w7,t3,um,av,hk,g0x0,wax1,wax2,wax3,j7,j1,q9,f4,y1]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hk,g0x0,wax3,q2,q0,q5,j0,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax3,q0,q1,j0,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax3,q0,q1,j0,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,wax2,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[t8,w0,w9,m0,w7,t3,t0,un,av,ur,ue,hs,rv,lmu2,xmu2,g0x0,wax2,q2,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,wax2,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[t8,w0,w9,m0,w7,t3,t0,un,av,ur,ue,hs,rv,lmu2,xmu2,g0x0,wax2,q2,j3]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w9,m0,w7,t3,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,q2,q1,q7]
      ·linarith only[t8,t5,w9,m0,w7,t3,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[t8,t5,t7,w9,m0,w7,t3,t0,ut,uv,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[t8,w0,w9,m0,w7,t3,t0,un,av,ur,ue,hs,rv,lmu,xmu,g0x0,wax2,q0,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax1,wax2,q2,q1,q7]
      ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,t7,w9,m0,w7,t3,ut,uv,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[t8,w0,w7,t3,t0,ut,ur,ue,hk,hs,rv,g0x0,wax0,wax1,wax2,j3]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[t5,w0,t6,w3,w9,m0,w7,t3,t0,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,q2,q0]
    ·linarith only[t5,w0,t6,w3,w9,m0,w7,t3,t0,av,ue,cm,hs,lmu2,xmu2,g0x0,y2,y,q2,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q1|q1
     ·linarith only[t5,w0,w3,w7,t3,un,ut,av,cm,hk,hs,lmu,xmu,g0x0,y2,y,q2,q0,q1]
     ·linarith only[t5,w7,t3,un,ut,uv,cm,ie,hk,hs,lmu2,xmu2,g0x0,y2,y,q2,q0,q1]
    ·rcases nu with q1|q1
     ·linarith only[t5,w0,t6,w3,w9,m0,w7,t3,t0,av,ue,cm,hk,lmu,xmu,g0x0,y2,y,q6,q1]
     ·rcases h.bucket hg with q5|⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0⟩
      ·linarith only[g0x0,q5]
      ·linarith only[w0,w7,t3,t0,ut,ur,ue,hk,hs,rv,xmu2,g0x0,y2,y,q0,q6,q1,j0]
      ·linarith only[w0,w7,t3,t0,ut,ur,ue,hk,hs,rv,xmu2,y2,y,q0,q6,q1,q5,j0]
      ·linarith only[w0,w7,t3,ut,ur,ue,cm,hk,hs,rv,xmu,y2,y,q2,q0,q6,q1,j0]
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
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,hw,high.eq,wax0,wax1,wax2,j2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q4]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j9]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,j2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6,j4,f0,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,j2,q6,q7]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases h.vCases with q5|⟨q5,j0,j5,j7,g8,g4⟩
       ·rcases step53 r (42) with j1|j1
        ·linarith only[h.q.ha,hg,high.eq,q6,q1,j1]
        ·rcases step53 p (158) with q9|q9
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0,q9]
         ·rcases step53 i (0) with j8|j8
          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,j4,f0,q5,j1,j8]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,q5,j1,q9,j8]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j2,f0,q5,j0,g4]
     ·rcases h.vCases with q1|⟨q1,q7,j3,j6,f8,y8⟩
      ·rcases step53 i (0) with q5|q5
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,f0,q1,q5]
       ·linarith only[h.q.he.2,q6,q1,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,q7]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4,j2,j9,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,y7,q4,q6,q7]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,y7,q2,q4,j2,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q2,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,j9,q6]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4,j2,j9,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q4,q6,q7]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax1,ge8,q2,q4,j2,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q2,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,j9,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,g0x0,g0x1,y,y2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end

section

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x187r2:MixRules62 .psi 64 ⟨38949978680,38949978680,-39999997000,7482855402,25163986090,-32646841092,-6056874902,0,790436842,120,723570287,1500967851,-13048745589,10,1190188985,0,663534962⟩ 386029199:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f6,g3⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q3,q8,g3,j9]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q3,q8,g3,j9,f5]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q0|⟨q0,q6,j4⟩
    ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,erz,az,q3,q8,q4,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q4,q1,j0]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ezr,erz,q3,q8,q4,q0,j1,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j1]
      ·rcases h.zero66 with j1|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,f4⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,q3,q8,q4,q0,q9,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j1,f4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j5,j7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,f4⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j1,f2,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j1,j8,f4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j5,j7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j7,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,q9]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q3,q8,q4,j7,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q3,q8,q4,j1,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q3,q8,q4,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q3,q8,q4,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j1,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,q3,q8,q4,q0,j5,j7]
      ·rcases h.neg hz with j1|⟨j1,f3⟩
       ·rcases h.vCases with q9|⟨q9,f2,f9,g1,y9,o0⟩
        ·rcases h.zero67 with j8|j8|j8|⟨j8,f4⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[j0,j8]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g9⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j8,f1]
          ·linarith only[h.q.hc,h.q.hL,h.cz,h.limit,re,ut,ez,erz,hz.hw,q3,q8,q4,q0,q9,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,erz,q3,q8,q4,q0,g9]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j7,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,f1]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g9⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ue,erz,q3,q8,q4,q0,f4,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,re,ut,ez,erz,q3,q8,q4,q0,g9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,ue,erz,hz.hw,q3,q8,q4,q0,j7,q9,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q8,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,f1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,ue,erz,hz.hw,q3,q8,q4,q0,j7,q9,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,q8,q2,q4,j7,j1,q9,f2,o0,ve,vr]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q8,q4,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q8,q4,j1,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.cz,h.pay.pole.1,un,ezr,q3,q8,q4,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q8,q4,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q8,q4,j1,q9]
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q8,q4,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q8,q4,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q8,q4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q8,q4,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ue,erz,q3,q8,q4,q0,f3,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q8,q4,q0,j7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,q8,q4,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j1]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.pay.floor,re,ue,ezr,erz,az,hz.hw,q3,q8,q4,q7]
   ·rcases h.fix with q0|⟨q0,q6,j4⟩
    ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.pos,ut,erz,az,q3,q8,q4,j2,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q4,j2,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,q3,q8,q4,j2,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,h.pay.pole.1,un,ezr,erz,q3,q8,q4,j2,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,re,ut,ez,erz,q3,q8,q4,j2,q0,j5,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.limit,h.pay.pole.1,un,ue,ez,ezr,q3,q8,q4,j2,q1,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q4,j2,q1,j7]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.pay.floor,re,ue,ezr,erz,az,hz.hw,q3,q8,q4,j2,q7]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q4,j2⟩
   ·rcases mix with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,ut,uv,rb,ez,ezr,q3,q8,q2,q6,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q8,q2,q6,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q8,q6,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,q3,q8,q2,q6,j3,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q8,q6,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q8,q6,j6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6,f8⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.pay.floor,re,ue,ezr,erz,az,hz.hw,q3,q8,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6,f8⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,ur,ezr,erz,q3,q8,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
   ·rcases mix with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,av,ez,ezr,erz,q3,q8,q2,q6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q8,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q8,q4,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q8,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f6⟩|⟨q3,q8,f6⟩|⟨q3,q8⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·rcases h.fix with q1|⟨q1,q7,j3⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q5|q5
      ·rcases step53 p (2509) with j1|j1
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,q5,j1,q9]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,h.pay.floor,ut,av,cm,hg,q8,q2,q6,q1,q5,q9]
       ·rcases step53 w (-646) with q9|q9
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,ut,cm,hg,lf,q8,q2,q6,q1,q5,j8]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.cz,ut,cm,hg,lf,q8,q2,q6,q1,q5,q9,j8]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q5,q9,j8]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,ut,cm,hg,q8,q2,q6,q1,q5,j1,j8]
      ·rcases h.bucket hg with j1|⟨j1,f3⟩|⟨j1,f3⟩|⟨j1,f3⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,ut,uv,lf,q8,q6,q1,q5,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,q8,q6,q5,j1,q9]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,h.pay.floor,ut,uv,av,lf,q8,q2,q6,q1,j1,f3]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,h.pay.floor,ut,uv,av,lf,q8,q2,q6,q1,j1,f3]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.cz,h.pay.floor,ut,uv,av,lf,q8,q2,q6,q1,j1,f3]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.floor,un,uk,cm,hg,q8,q2,q6,q7,j3]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q8,q2,q0,j4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,q2,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,q2,j4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q3,q8,j4,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,j4,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,q8,q2,q0,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q2,q0,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,q3,f6,q4,j4]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q6]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,f6,q2,q6]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,f6,q4]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,q8,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pole.1;have t3:=h.pay.pos;have t5:=h.q.he.2;have t6:=h.q.hv.1;have t8:=h.q.hc;have w0:=h.q.hi;have w3:=h.q.ha;have w7:=h.cz;have w9:=h.b0;have m0:=h.so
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
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,hL,wax1,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,q0,q7,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,q0,q7,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,q0,q1,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,hL,wax0,wax1,q0,q7]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,q0,q7,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,q0,q7,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,q0,q1,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,hL,wax1,q2,q5,j0]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,q1,j0,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,q1,j0,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,q1,q5,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,hL,wax1,q2,q5,j0]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,q1,j0,j7]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,q1,j0,j7]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,q1,q5,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,q0,q1,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax3,q0,q1,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax3,q0,q1,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax1,wax3,q2,q5,j0]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax3,q1,q5,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax1,wax3,q2,q5,j0]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax3,q1,q5,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax3,q0,q1,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax3,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax3,q0,q1,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax3,q0,q1,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax1,wax3,q2,q5,j0]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax3,q1,q5,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax1,wax3,q2,q5,j0]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hs,g0x0,wax1,wax3,q2,q0,j7]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hs,g0x0,wax3,q2,q0,q5,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax3,q0,q1,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax3,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,av,ue,hs,rv,lmu2,g0x0,wax2,q2,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,t6,w3,w9,m0,w7,t3,t0,av,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,av,ue,hs,rv,lmu2,g0x0,wax2,q2,j3]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,av,ue,hs,rv,lmu,g0x0,wax2,q0,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,un,uv,hg,hs,wax0,wax2,q2,q1,j6]
      ·rcases h.vCases with q5|⟨q5,j0,j5,j7,g8,g4⟩
       ·rcases step53 w (0) with j1|j1
        ·linarith only[t8,w0,w7,t3,t0,re,uk,ue,hk,g0x0,wax0,wax2,j3,q5,j1]
        ·rcases h.uCases with q9|⟨q9,f2,f9,g1,y9⟩
         ·rcases step53 i (0) with j8|j8
          ·linarith only[t8,t5,t6,w9,m0,w7,t3,t0,hs,g0x0,wax0,wax2,j3,j1,q9,j8]
          ·linarith only[t8,t5,w9,m0,w7,t3,t0,re,hs,g0x0,wax0,wax2,j3,q5,q9,j8]
         ·linarith only[t8,t5,w0,w7,t3,uk,ur,hk,g0x0,wax0,wax2,j3,q5,q9,f2]
       ·have vr:=hv q5
        rcases nearDiv53 nuq2 with j1|⟨j1,f3⟩
        ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,hs,g0x0,wax0,wax2,q2,j3,q5,g4,j1]
        ·rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
         ·linarith only[t5,vr,q9]
         ·linarith only[t8,t5,w0,w9,m0,w7,t3,t0,hs,g0x0,wax0,wax2,j3,q5,g4,q9]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[t5,w0,t6,w3,w9,m0,w7,t3,t0,av,cm,hs,hL,lmu2,g0x0,y2,y,q2,q0]
    ·linarith only[t5,w0,w9,m0,w7,t3,t0,re,un,av,cm,hs,rv,lmu2,g0x0,y2,y,q2,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q1|q1
     ·linarith only[t5,w0,t6,w3,w9,m0,w7,t3,t0,av,cm,hs,lmu,g0x0,y2,y,q2,q0,q1]
     ·linarith only[t5,w0,h.q.hv.2,w9,m0,w7,t3,t0,uv,cm,hs,lmu2,g0x0,y2,y,q2,q0,q1]
    ·rcases nu with q1|q1
     ·linarith only[t5,w0,t6,w3,w9,m0,w7,t3,t0,av,ue,cm,hs,lmu,g0x0,y2,y,q6,q1]
     ·linarith only[t5,w0,w9,m0,w7,t3,ut,uv,ue,cm,hs,rv,g0x0,y2,y,q0,q6,q1]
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
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.uCases with q0|⟨q0,q6,j4,f0,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (28) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q4,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q4,q6,j4]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax3,j9]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.uCases with q0|⟨q0,q6,j4,f0,f7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax2,j2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,j2,q6,j4]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6,j4,f0,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,j2,q7]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases h.vCases with q5|⟨q5,j0,j5,j7,g8,g4⟩
       ·rcases step53 a (0) with j1|j1
        ·rcases step53 k (53) with q9|q9
         ·rcases step53 r (42) with j8|j8
          ·linarith only[h.q.ha,hg,high.eq,q6,q1,j8]
          ·linarith only[high.eq,g0x0,wax0,j1,q9,j8]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,f0,q5,q9]
        ·rcases step53 p (158) with q9|q9
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0,q9]
         ·rcases step53 i (0) with j8|j8
          ·linarith only[h.q.hc,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,j4,f0,q5,j1,j8]
          ·linarith only[h.q.hc,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,q1,q5,q9,j8]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j2,f0,q5,j0,g4]
     ·rcases h.vCases with q1|⟨q1,q7,j3,j6,f8,y8⟩
      ·rcases step53 i (0) with q5|q5
       ·rcases step53 k (53) with j1|j1
        ·linarith only[lm,high.eq,g0x0,wax0,q6,q1,q5,j1]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,f0,q1,j1]
       ·linarith only[h.q.he.2,q6,q1,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,q7]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4,j2,j9,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q7]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q2,j2,j9,q6]
     ·rcases h.vCases with q0|⟨q0,q6,j4,f0,f7,o3⟩
      ·rcases extra with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q4,j9,q0,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q0,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,j9,q6]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4,j2,j9,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q7]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q2,j2,j9,q6]
     ·rcases h.vCases with q0|⟨q0,q6,j4,f0,f7,o3⟩
      ·rcases extra with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q2,q4,j9,q0,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q0,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,j9,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q2|⟨q2,q4,j2,j9,f5,y3⟩
   ·rcases hb2 g0x0 with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q0,q6]
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6,f8⟩|⟨q1,q7,j3,j6,f8⟩
     ·rcases h.cash67 with q5|⟨q5,j0⟩
      ·linarith only[q1,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,j0]
     ·rcases step53 p (53) with q5|q5
      ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q0,q1,q7,j3,j6,q5]
      ·rcases step53 i (0) with j1|j1
       ·linarith only[h.q.hL,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,j3,j6,j1]
       ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,q7,q5,j1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,q7,j6]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q0,q1,q7,j6]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q0,q1,q7,j6]
   ·rcases hb2 g0x0 with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q4,y3,q0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q4,y3,q0,q6]
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6,f8⟩|⟨q1,q7,j3,j6,f8⟩
     ·linarith only[f5,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q4,y3,q0,j6]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q2,q4,j3]
     ·linarith only[ie,high.w2,q2,q4,q7]
     ·linarith only[ie,high.w2,q2,q4,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q2|⟨q2,q4,j2⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y,y2,q2,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2]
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
theorem payCase72x64x154r14:MixRules62 .psi 64 ⟨31311438699,14875553996,-39999997000,4179413535,27221225125,-17837169011,-5058393936,0,1591852005,40000000120,1108141554,1548139129,-14280687504,10,1388165671,0,719632042⟩ 375222774:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f6,g3⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,un,ut,ezr,erz,kwz,q8,g3,j9]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pos,un,ut,ezr,erz,kwz,q8,g3,j9,f5]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q0|⟨q0,q6,j4⟩
    ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q3,q8,q4,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q3,q8,q4,q0,q1,j0]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q4,q0,j7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q4,q0,j5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j1]
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q3,q8,q4,j7,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q3,q8,q4,j7,f3,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,j1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q3,q8,q4,j7,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q3,q8,q4,j7,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q4,q0,j5,j7]
      ·rcases h.neg hz with j1|⟨j1,f3⟩
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,f4⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q3,q8,q4,j7,q9,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,j8]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,f4⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q8,q4,j7,f2,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q8,q4,q0,f4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,f4⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q8,q4,j7,q9,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,f4⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q8,q4,j7,q9,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,f4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q4,q0,j7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,j8]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q8,q4,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q8,q4,j1,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q8,q4,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q8,q4,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q8,q4,j1,q9]
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f3⟩|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q3,q8,q4,j7,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q8,q4,j7,f3,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,j1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q8,q4,j7,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q8,q4,j7,j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q4,q0,j7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q4,q0,q9]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·rcases splitGap53 h.modT (by decide) (34) with q5|q5
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ezr,erz,az,q3,q8,q4,q7,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q8,q4,q5]
   ·rcases h.fix with q0|⟨q0,q6,j4⟩
    ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,ut,erz,az,q3,q8,q4,j2,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,q3,q8,q4,j2,q0,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q3,q8,q4,j2,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.limit,ut,ez,ezr,q3,q8,q4,j2,q0,q1,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,q3,q8,q4,j2,q0,j5,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.limit,ut,ez,ezr,q3,q8,q4,j2,q0,q1,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.limit,ut,ez,ezr,q3,q8,q4,j2,q0,q1,j7]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.pay.floor,ezr,erz,q3,q8,q4,j2,q7]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q4,j2⟩
   ·rcases mix with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,rb,ez,q3,q8,q2,q6,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q2,q6,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ezr,q3,q8,q6,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q2,q6,j3,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,rb,ez,q3,q8,q2,q6,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,rb,ez,q3,q8,q2,q6,j6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6,f8⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,q3,q8,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6,f8⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,q3,q8,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
   ·rcases mix with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,av,ez,ezr,erz,az,q3,q8,q2,q6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q8,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q8,q4,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q8,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f6⟩|⟨q3,q8,f6⟩|⟨q3,q8⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·rcases h.fix with q1|⟨q1,q7,j3⟩
     ·rcases step53 p (2509) with q5|q5
      ·rcases splitMultiple53 hb0 (by decide) (-49) with j1|j1
       ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,ie,q8,q2,q6,q1,q5,j1]
       ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,hg,ie,q8,q2,q6,q1,j1]
      ·rcases step53 w (-646) with j1|j1
       ·rcases h.bucket hg with q9|⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,ie,lf,q8,q2,q6,q1,q9,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hg,ie,lf,q8,q2,q6,q1,j1,j8]
        ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,q8,q2,q6,q1,q9,f2]
        ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,q8,q2,q6,q1,q9,f2]
        ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,q8,q2,q6,q1,q9,f2]
       ·rcases h.vCases with q9|⟨q9,f2,f9,g1,y9,o0⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
         ·linarith only[h.q.hL,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,ie,q8,q2,q6,q1,q5,j1,q9,j8]
         ·linarith only[h.q.hL,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,hg,ie,q8,q2,q6,q1,q5,q9,j8]
        ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,uk,cm,hg,ie,lf,q8,q2,q6,q1,q9,f2]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,av,uk,cm,hg,ie,q8,q2,q6,j3]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q8,q2,q0,j4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q3,q8,q2,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q3,q8,q2,j4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q8,j4,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q3,q8,j4,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q8,q2,q0,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,q3,q8,q2,q0,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j5⟩|⟨q5,j0,j5⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,q3,q8,q0,q1,q7,j5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q6]
    ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,her,q3,f6,q4,j4]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q6]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,f6,q2,q6]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,q3,f6,q4]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,q3,q8,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pole.1;have t3:=h.pay.pos;have t4:=h.q.he.1;have t6:=h.q.hv.1;have t8:=h.q.hc;have w0:=h.q.hi;have w3:=h.q.ha;have w7:=h.cz;have w8:=h.bi;have m0:=h.so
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
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,hL,wax1,q2,q1,q7]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,q0,q7,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,q0,q7,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,q0,q1,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,hL,wax0,wax1,q0,q7]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q7,j6]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q7,j6]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q1,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,hL,wax1,q2,q5,j0]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,q1,j0,j7]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,q1,j0,j7]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,q1,q5,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,hL,wax1,q2,q5,j0]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,q1,j0,j7]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,q1,j0,j7]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,q1,q5,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,q0,q1,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax3,q0,q1,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q1,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j0]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax3,q1,q5,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j0]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax3,q1,q5,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax3,q0,q1,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax3,q0,q1,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q1,j3]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j0]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax3,q1,q5,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j0]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,ie,hs,g0x0,wax1,wax3,q2,q0,j7]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,ie,hs,g0x0,wax3,q2,q0,q5,j5]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax3,q0,q1,j5]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5,j7⟩|⟨q5,j0,j5⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q1,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t4,w0,w3,w8,m0,w7,t3,t0,un,ur,ie,hs,lmu2,g0x0,wax2,q2,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t4,t6,w3,w8,m0,w7,t3,t0,av,hg,ie,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t4,w0,w3,w8,m0,w7,t3,t0,un,ur,ie,hs,lmu2,g0x0,wax2,q2,j3]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t4,w0,w3,w8,m0,w7,t3,t0,un,ur,ie,hs,lmu,g0x0,wax2,q0,j3]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t4,w8,m0,w7,t3,um,ut,uv,hg,ie,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[t8,t4,h.q.hr,w8,m0,w7,t3,t0,ur,ie,hs,rv,g0x0,wax0,wax2,j3]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[t4,t6,w3,w8,m0,w7,t3,t0,av,cm,ie,hs,hL,lmu2,g0x0,y2,y,q2,q0]
    ·linarith only[t4,w0,w3,w8,m0,w7,t3,t0,av,ur,cm,ie,hs,lmu2,g0x0,y2,y,q2,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q1|q1
     ·linarith only[t4,t6,w3,w8,m0,w7,t3,t0,av,cm,ie,hs,lmu,g0x0,y2,y,q2,q0,q1]
     ·linarith only[t4,w8,m0,w7,t3,um,ut,uv,cm,ie,hk,lmu2,g0x0,y2,y,q2,q0,q1]
    ·rcases nu with q1|q1
     ·linarith only[t4,t6,w3,w8,m0,w7,t3,t0,av,ur,cm,ie,hs,lmu,g0x0,y2,y,q6,q1]
     ·linarith only[t4,w0,w8,m0,w7,t3,un,ut,ue,cm,ie,hs,g0x0,y2,y,q2,q0,q1]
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
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases step53 r (57) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,q4,q0]
     ·rcases h.uCases with q1|⟨q1,q7,j3,j6,f8⟩
      ·rcases h.vCases with q5|⟨q5,j0,j5,j7,g8,g4⟩
       ·rcases step53 k (35) with j1|j1
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,q4,q0,q1,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q4,q0,q1,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q4,q1,q5,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,q4,q7,j3]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax3,j9]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q1|q1
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·rcases h.vCases with q5|⟨q5,j0,j5,j7,g8,g4⟩
       ·rcases h.uCases with j1|⟨j1,f3,g0,g6,y0⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax2,j2,q0,q1,q5,j1]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q0,g0]
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q0,j0,j7]
     ·rcases h.uCases with q1|⟨q1,q7,j3,j6,f8⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,j2,q0,q1]
      ·rcases step53 r (46) with q5|q5
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q0,j3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax2,j2,q1,q7,q5]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2⟩|⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2⟩|⟨q2,q4,j2,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6,j4,f0,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (23) with j1|j1
        ·rcases step53 r (42) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
         ·rcases h.vCases with j8|⟨j8,f4,y1,o1,y6,o2⟩
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q7,q5,j1,q9,j8]
          ·linarith only[q0,y6]
        ·rcases step53 p (27) with q9|q9
         ·rcases step53 r (42) with j8|j8
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j8]
          ·rcases h.vCases with f1|⟨f1,g9,o4,o5,y4,o6⟩
           ·rcases h.uCases with g5|⟨g5,o7,y5,o8,o9⟩
            ·rcases step53 T (99) with g2|g2
             ·rcases step53 p (15) with d10x0|d10x0
              ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q7,q5,j8,g2,d10x0]
              ·rcases splitGap53 h.modT (by decide) (24) with d11x0|d11x0
               ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q7,q5,q9,j8,d11x0]
               ·linarith only[un,g2,d11x0]
             ·rcases step53 k (52) with d10x0|d10x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d10x0]
              ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,j2,q7,q5,j8,f1,g5,g2,d10x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,y5]
           ·linarith only[un,j1,y4]
         ·rcases step53 w (85) with j8|j8
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,un,av,hg,high.eq,wax0,wax1,wax2,j2,q7,q5,j1,j8]
          ·rcases h.vCases with f1|⟨f1,g9,o4,o5,y4,o6⟩
           ·rcases h.uCases with g5|⟨g5,o7,y5,o8,o9⟩
            ·rcases step53 k (52) with g2|g2
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,g2]
             ·rcases step53 T (96) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q7,q5,j8,f1,g5,g2,d10x0]
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q5,q9,j8,f1,g5,g2,d10x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,y5]
           ·linarith only[un,j1,y4]
       ·rcases h.uCases with j1|⟨j1,f3,g0,g6,y0⟩
        ·rcases step53 p (48) with q9|q9
         ·rcases step53 T (84) with j8|j8
          ·rcases step53 k (53) with f1|f1
           ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q7,q9,j8,f1]
           ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q7,j1,q9,j8,f1]
          ·rcases step53 k (53) with f1|f1
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q7,q5,j1,f1]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q7,q5,j1,q9,f1]
         ·rcases step53 k (53) with j8|j8
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q7,q5,j1,q9,j8]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q7,q5,j1,j8]
        ·rcases step53 k (53) with q9|q9
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j8|j8
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q5,q9,j8]
          ·rcases step53 r (44) with f1|f1
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,q5,j8,f1]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q7,q9,f1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,j2,q7,j1,g0,q9]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases step53 r (42) with q5|q5
       ·linarith only[h.q.ha,hg,high.eq,q6,q1,q5]
       ·rcases h.vCases with j1|⟨j1,f3,g0,g6,y0,g7⟩
        ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
         ·rcases step53 p (158) with j8|j8
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q6,f0,q9,j8]
          ·rcases step53 k (53) with f1|f1
           ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,j4,q5,j1,q9,j8,f1]
           ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,q2,j2,q0,f0,q5,j1,q9,f1]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0,j1,q9]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,j2,f0,j1,f3,g7]
     ·rcases h.vCases with q1|⟨q1,q7,j3,j6,f8,y8⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0,q1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,q7]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f0]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4,j2,j9,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q7]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q2,j2,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q2,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,j9,q6]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9⟩|⟨q2,q4,j2,j9,f5⟩|⟨q2,q4,j2,j9,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3⟩|⟨q1,q7⟩|⟨q1,q7,j3,j6⟩|⟨q1,q7,j3⟩|⟨q1,q7,j3,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q7]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,q2,j2,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q2,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,j9,q6]
     ·rcases extra with ⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4⟩|⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4⟩|⟨q0,q6,j4,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,j9,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y,y2,q2,q4]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0⟩|⟨q0,q6,j4,f0,f7⟩|⟨q0,q6,j4,f0,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q7]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q0,q6,f0]
    ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,q2,q0,f0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q6,f0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q6,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q2|⟨q2,q4,j2⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,g0x0,g0x1,y,y2,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,lm,high.eq,high.w2,g0x1,y,y2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
