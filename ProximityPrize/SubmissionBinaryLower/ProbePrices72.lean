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
theorem payCase72x64x231probe1r0:MixRules62 .psi 64 ⟨3299047682,3030218415,-3384603126,652600109,2108349392,-2760949100,-509152699,0,63961279,120,61693688,124215651,-1104029640,10,103224639,0,38620958⟩ 57257110:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,j9,g2,g9⟩|⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9⟩
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j9,g9,f0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j9,g9,f0,f5]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q0|⟨q0,q6,j5⟩
    ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q3,j9,q4,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,j9,q4,q1,q9]
      ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f4⟩|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j4,j7,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q3,j9,q4,j2,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j4,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j2]
      ·rcases h.zero66 with j2|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,j9,q4,q0,j7,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j2,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,f2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j2,j0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,q8]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,j9,q4,q0,j7,j2,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j2,j0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j2,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j0]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,j9,q4,j7,j2,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,j9,q4,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,j9,q4,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j4,j2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,j9,q4,q0,j4,j7]
      ·rcases h.neg hz with j2|⟨j2,f4⟩
       ·rcases h.vCases with q8|⟨q8,f2,y0,y1,y3,g8⟩
        ·rcases h.zero67 with j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,j6,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,j9,q4,q0,j0,f3,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,j6,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,j9,q4,q0,j7,q8,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,j9,q4,q0,q8,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,j9,q4,q0,j7,q8,j0]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,erz,q3,j9,q4,q0,j7,q8,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,j9,q4,q0,q8,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,j9,q4,q0,j7,q8,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,j9,q4,q0,q8,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,j9,q4,q0,j7,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,j6]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,j9,q2,q4,j7,j2,q8,f2,g8,ve,vr]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,j9,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,j9,q4,j2,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,av,ezr,q3,j9,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,j9,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,j9,q4,j2,q8]
      ·rcases h.zero67 with j2|j2|j2|⟨j2,f4⟩|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q3,j9,q4,q8,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,j9,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,j9,q4,q0,j7,f4,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,j9,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,j9,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,j9,q4,q0,j7,j2]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,j9,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,j9,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,j9,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,j9,q4,q0,q8,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,j9,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,j9,q4,q0,q8]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,ezr,erz,q3,j9,q4,q7]
   ·rcases h.fix with q0|⟨q0,q6,j5⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,rb,ez,erz,q3,j9,q4,j3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.pay.floor,ezr,erz,q3,j9,q4,j3,j5]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q4,j3⟩
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,q3,j9,q2,q6,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,q3,j9,q2,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,j9,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,j9,q2,q6,j1,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,j9,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,j9,q6,j8]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,ezr,erz,q3,j9,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,ezr,erz,az,hz.hw,q3,j9,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,re,av,ez,ezr,erz,hz.hw,q3,j9,q2,q6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j9,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j9,q4,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,j9,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9,g2⟩|⟨q3,j9,g2⟩|⟨q3,j9⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,j9,q2,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j9,q2,q0,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,j9,q2,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,j9,q2,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q3,j9,j5,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,j9,j5,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,j9,q2,q0,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,j9,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,j9,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j9,q2,q0,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j9,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,j9,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,q3,g2,q4,j5]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q6]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,g2,q2,q6]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,g2,q4]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,j9,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have o9:=h.pay.pos;have t1:=h.q.he.2;have t2:=h.q.hv.1;have t4:=h.q.hc;have t6:=h.q.hi;have t8:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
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
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,hL,wax1,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q7,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q7,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,hL,wax0,wax1,q0,q7]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q0,q7,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q0,q7,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,hL,wax1,q2,q5,q9]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q1,q9,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q1,q9,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,hL,wax1,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q1,q9,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q1,q9,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q1,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax3,q0,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,wax3,q0,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,wax3,q0,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax3,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,wax3,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,wax3,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax3,q1,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax3,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax3,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,wax3,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax3,q1,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,wax3,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,wax3,q2,q5,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hs,g0x0,wax1,wax3,q2,q0,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hs,g0x0,wax3,q2,q0,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax3,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,av,ue,hs,rv,lmu2,g0x0,wax2,q2,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,av,ue,hs,rv,lmu2,g0x0,wax2,q2,j1]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax2,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax2,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,av,ue,hs,rv,lmu,g0x0,wax2,q0,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax2,q2,q1,q7]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax2,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax2,q2,q1,j8]
      ·rcases h.vCases with q5|⟨q5,q9,j4,j7,g3,g1⟩
       ·rcases step53 w (0) with j2|j2
        ·linarith only[t4,t6,h.bi,w1,o9,o6,re,uk,ue,hk,g0x0,wax0,wax2,j1,q5,j2]
        ·rcases h.uCases with q8|⟨q8,f2,y0,y1,y3⟩
         ·rcases step53 i (0) with j0|j0
          ·linarith only[t4,t1,t2,w4,w6,w1,o9,o6,hs,g0x0,wax0,wax2,j1,j2,q8,j0]
          ·linarith only[t4,t1,w4,w6,w1,o9,o6,re,hs,g0x0,wax0,wax2,j1,q5,q8,j0]
         ·linarith only[t4,t1,t6,h.bi,w1,o9,uk,ur,hk,g0x0,wax0,wax2,j1,q5,q8,f2]
       ·have vr:=hv q5
        rcases nearDiv53 nuq2 with j2|⟨j2,f4⟩
        ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,hs,g0x0,wax0,wax2,q2,j1,q5,g1,j2]
        ·rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
         ·linarith only[t1,vr,q8]
         ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,hs,g0x0,wax0,wax2,j1,q5,g1,q8]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[t1,t6,t2,t8,w4,w6,w1,o9,o6,av,cm,hs,hL,lmu2,g0x0,y2,y,q2,q0]
    ·linarith only[t1,t6,t8,w4,w6,w1,o9,o6,un,av,ue,cm,hs,lmu2,g0x0,y2,y,q2,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q1|q1
     ·linarith only[t1,t6,t8,w4,w6,w1,o9,o6,un,av,cm,hs,lmu,g0x0,y2,y,q2,q0,q1]
     ·linarith only[t1,t6,h.q.hv.2,w4,w6,w1,o9,o6,uv,cm,hs,lmu2,g0x0,y2,y,q2,q0,q1]
    ·rcases nu with q1|q1
     ·linarith only[t1,t6,t2,w4,w6,w1,o9,o6,un,av,ue,cm,hs,lmu,g0x0,y2,y,q6,q1]
     ·linarith only[t1,t6,w4,w6,w1,o9,ut,uv,ue,cm,hs,rv,g0x0,y2,y,q0,q6,q1]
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
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.uCases with q0|⟨q0,q6,j5,f1,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (28) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q4,q6,j5]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax3,f0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.uCases with q0|⟨q0,q6,j5,f1,f8⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax2,j3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,j3,q6,j5]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6,j5,f1,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,q7]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases h.vCases with q5|⟨q5,q9,j4,j7,g3,g1⟩
       ·rcases step53 a (0) with j2|j2
        ·rcases step53 k (53) with q8|q8
         ·rcases step53 r (42) with j0|j0
          ·linarith only[h.q.ha,hg,high.eq,q6,q1,j0]
          ·linarith only[high.eq,g0x0,wax0,j2,q8,j0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,f1,q5,q8]
        ·rcases step53 p (158) with q8|q8
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q6,f1,q8]
         ·rcases step53 b (0) with j0|j0
          ·linarith only[h.q.hc,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q6,j5,f1,q5,j2,q8,j0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q6,q1,q5,q8,j0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,f1,q5,q9,g1]
     ·rcases h.vCases with q1|⟨q1,q7,j1,j8,g0,y5⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with j2|j2
        ·rcases step53 k (53) with q8|q8
         ·linarith only[lm,high.eq,g0x0,wax0,q6,q1,j2,q8]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,f1,q1,q5,q8]
        ·linarith only[h.q.he.2,q6,q1,j2]
       ·linarith only[h.q.he.2,h.bi,q6,q1,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q7]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q6,f1]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q6,f1]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4,j3,f0,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q7]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q2,j3,f0,q6]
     ·rcases h.vCases with q0|⟨q0,q6,j5,f1,f8,g4⟩
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q0,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4,j3,f0,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q7]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q2,j3,f0,q6]
     ·rcases h.vCases with q0|⟨q0,q6,j5,f1,f8,g4⟩
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q0,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q2|⟨q2,q4,j3,f0,f5,g5⟩
   ·rcases hb2 g0x0 with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q0,q6]
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7,j1,j8,g0⟩
     ·rcases h.cash67 with q5|⟨q5,q9⟩
      ·linarith only[q1,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.floor,av,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q9]
     ·rcases step53 p (53) with q5|q5
      ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q0,q1,q7,j1,j8,q5]
      ·rcases step53 b (0) with j2|j2
       ·linarith only[h.q.hL,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,j1,j8,q5,j2]
       ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,q7,q5,j2]
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,q7,j8]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q0,q1,q7,j8]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q0,q1,q7,j8]
   ·rcases hb2 g0x0 with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q4,g5,q0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,y2,q2,q4,g5,q0,q6]
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7,j1,j8,g0⟩
     ·linarith only[f5,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q4,g5,q0,j8]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q2,q4,j1]
     ·linarith only[ie,high.w2,q2,q4,q7]
     ·linarith only[ie,high.w2,q2,q4,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q2|⟨q2,q4,j3⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y,y2,q2,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]

theorem payCase72x64x316probe1r0:MixRules62 .psi 64 ⟨39714910632,36873116209,-39999997000,8284590393,24361047236,-32645637229,-6139042981,0,666541294,120,724176780,1538013656,-12866292612,10,1227671252,0,0⟩ 1325934634:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,j9,g2,g9⟩|⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9⟩
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j9,f0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j9,f0,f5]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q0|⟨q0,q6,j5⟩
    ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q3,q4,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,q1,q9]
      ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f4⟩|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q4,q0,j2,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2]
      ·rcases h.zero66 with j2|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q4,q0,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q4,q0,j2,j0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j2,f2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2,j0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2,q8]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2,j0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q4,j2,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q4,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q4,q0,j4,j7]
      ·rcases h.neg hz with j2|⟨j2,f4⟩
       ·rcases h.vCases with q8|⟨q8,f2,y0,y1,y3,g8⟩
        ·rcases h.zero67 with j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,j6,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q3,q4,q0,f3,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,j6,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q4,q0,q8,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q4,q0,j7,q8,j0]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q4,q0,j7,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q4,q0,q8,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q4,q0,j7,q8,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q4,q0,q8,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q4,j7,j2,q8,f2,g8,ve,vr]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q4,j2,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q4,j2,q8]
      ·rcases h.zero67 with j2|j2|j2|⟨j2,f4⟩|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,erz,q3,q4,q0,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q3,q4,q0,f4,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q4,q0,j7,j2]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,ezr,erz,q3,q4,q7]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,rb,ez,ezr,erz,az,hz.hw,q3,q4,j3]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q4,j3⟩
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,q3,q2,q6,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q2,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q2,q6,j1,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q6,j8]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,ezr,erz,q3,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,ezr,erz,az,hz.hw,q3,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,re,av,ez,ezr,erz,hz.hw,q3,q2,q6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q4,j3]
   ·rcases h.vCases with q0|⟨q0,q6,j5,f1,f8,g4⟩
    ·rcases h.fix with q1|⟨q1,q7,j1⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
      ·linarith only[h.q.hv.1,ez,kwz,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,ut,q4,q0,q1,q5]
     ·rcases h.uCases with q5|⟨q5,q9,j4,j7,g3⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with j2|j2
       ·linarith only[h.q.hv.1,ez,kwz,q2,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,q4,q0,q1,q5,j2]
      ·rcases h.cash67 with j2|⟨j2,f4⟩
       ·linarith only[q1,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,kwz,q2,q4,q0,q5,j4,f4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,q2,q4,q0,g4,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9,g2⟩|⟨q3,j9,g2⟩|⟨q3,j9⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.cz,h.pay.pos,ut,uv,uk,cm,hg,q2,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q3,q2,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,q6]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q3,j5,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,j5,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,q2,q0,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,q3,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,q0,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,q2,q4,j5]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q6]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q2,q6]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,q4]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have o9:=h.pay.pos;have t1:=h.q.he.2;have t2:=h.q.hv.1;have t4:=h.q.hc;have t6:=h.q.hi;have t8:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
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
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,hL,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q7,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q7,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,hL,wax0,q0,q7]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q0,q7,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q0,q7,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,hL,q2,q5,q9]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q9,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q9,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,hL,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q1,q9,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q1,q9,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q1,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,q7]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q0,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q0,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,q2,q5,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q1,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,q2,q5,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,q1,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q1,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,q2,q5,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q1,j7]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,q2,q5,q9]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax1,q2,q5,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hs,g0x0,wax1,q2,q0,j7]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hs,g0x0,q2,q0,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,av,ue,hs,rv,lmu2,g0x0,q2,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,q7]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t1,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,av,ue,hs,rv,lmu2,g0x0,q2,j1]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q2,q1,q7]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,av,ue,hs,rv,lmu,g0x0,q0,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q2,q1,q7]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,q2,q1,j8]
      ·rcases h.vCases with q5|⟨q5,q9,j4,j7,g3,g1⟩
       ·rcases step53 w (0) with j2|j2
        ·linarith only[t4,t6,h.bi,w1,o9,o6,h.oddLimit,re,ue,yn,hk,g0x0,wax0,j1,q5,j2]
        ·rcases h.uCases with q8|⟨q8,f2,y0,y1,y3⟩
         ·rcases step53 i (0) with j0|j0
          ·linarith only[t4,t1,t2,w4,w6,w1,o9,o6,hs,g0x0,wax0,j1,j2,q8,j0]
          ·linarith only[t4,t1,w4,w6,w1,o9,o6,re,hs,g0x0,wax0,j1,q5,q8,j0]
         ·linarith only[t4,t1,t6,h.bi,w1,o9,uk,ur,hk,g0x0,wax0,j1,q5,q8,f2]
       ·have vr:=hv q5
        rcases nearDiv53 nuq2 with j2|⟨j2,f4⟩
        ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,hs,g0x0,wax0,q2,j1,q5,g1,j2]
        ·rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
         ·linarith only[t1,vr,q8]
         ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,hs,g0x0,wax0,j1,q5,g1,q8]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·linarith only[t1,t6,t2,t8,w4,w6,w1,o9,o6,av,cm,hs,hL,lmu2,g0x0,y2,q2]
   ·linarith only[t1,t6,w4,w6,w1,o9,ut,uv,ue,cm,hs,rv,lmu2,g0x0,y2,q2]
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
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,j3]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.uCases with q0|⟨q0,q6,j5,f1,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (28) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,q4,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,q4,q6,j5]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,f0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.uCases with q0|⟨q0,q6,j5,f1,f8⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,j3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,j3,q6,j5]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6,j5,f1,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,j3,q7]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases h.vCases with q5|⟨q5,q9,j4,j7,g3,g1⟩
       ·rcases step53 a (0) with j2|j2
        ·rcases step53 k (53) with q8|q8
         ·rcases step53 r (42) with j0|j0
          ·linarith only[h.q.ha,hg,high.eq,q6,q1,j0]
          ·linarith only[high.eq,g0x0,wax0,j2,q8,j0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,f1,q5,q8]
        ·rcases step53 p (158) with q8|q8
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,q6,f1,q8]
         ·rcases step53 b (0) with j0|j0
          ·linarith only[h.q.hc,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,q6,j5,f1,q5,j2,q8,j0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,q6,q1,q5,q8,j0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,j3,f1,q5,q9,g1]
     ·rcases h.vCases with q1|⟨q1,q7,j1,j8,g0,y5⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with j2|j2
        ·rcases step53 k (53) with q8|q8
         ·linarith only[lm,high.eq,g0x0,wax0,q6,q1,j2,q8]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,f1,q1,q5,q8]
        ·linarith only[h.q.he.2,q6,q1,j2]
       ·linarith only[h.q.he.2,h.bi,q6,q1,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q7]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,j3,q0,q6,f1]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,j3,q0,q6,f1]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4,j3,f0,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,q6,q7]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,q2,j3,f0,q6]
     ·rcases h.vCases with q0|⟨q0,q6,j5,f1,f8,g4⟩
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,q2,q4,f0,q0,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q2,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q2,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4,j3,f0,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,ge8,q6,q7]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,ge8,q2,j3,f0,q6]
     ·rcases h.vCases with q0|⟨q0,q6,j5,f1,f8,g4⟩
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,ge8,q2,q4,f0,q0,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q2,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q2,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q2|⟨q2,q4,j3,f0,f5,g5⟩
   ·rcases hb2 g0x0 with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,q0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,q0,q6]
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7,j1,j8,g0⟩
     ·rcases h.cash67 with q5|⟨q5,q9⟩
      ·linarith only[q1,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.floor,av,lm,high.eq,g0x0,g0x1,y2,q2,q0,q9]
     ·rcases step53 p (53) with q5|q5
      ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y2,q0,q1,q7,j1,j8,q5]
      ·rcases step53 b (0) with j2|j2
       ·linarith only[h.q.hL,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y2,q2,q0,q1,j1,j8,q5,j2]
       ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y2,q2,q0,q1,q7,q5,j2]
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y2,q2,q0,q1,q7,j8]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q0,q1,q7,j8]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q0,q1,q7,j8]
   ·rcases hb2 g0x0 with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y2,q2,q4,g5,q0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y2,q2,q4,g5,q0,q6]
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7,j1,j8,g0⟩
     ·linarith only[f5,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y2,q2,q4,g5,q0,j8]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q2,q4,j1]
     ·linarith only[ie,high.w2,q2,q4,q7]
     ·linarith only[ie,high.w2,q2,q4,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q2|⟨q2,q4,j3⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y2,q2,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y2,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y2]

theorem payCase72x64x316probe6r0:MixRules62 .psi 64 ⟨30814116539,29917854473,-31676226160,6329049210,19465474070,-25794522880,-5259996750,0,1159009654,40000000120,591251802,861171296,-10254517106,10,985984716,0,0⟩ 1051763074:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,j9,g2,g9⟩|⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9⟩
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j9,f0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,j9,f0,f5]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q0|⟨q0,q6,j5⟩
    ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,az,q3,q4,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q4,q1,q9]
      ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f4⟩|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q4,q0,j2,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2]
      ·rcases h.zero66 with j2|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q4,q0,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,f2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2,j0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2,q8]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j2,j0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,f3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j7,j2,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j0]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j2,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j4,j2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q4,q0,j4,j7]
      ·rcases h.neg hz with j2|⟨j2,f4⟩
       ·rcases h.vCases with q8|⟨q8,f2,y0,y1,y3,g8⟩
        ·rcases h.zero67 with j0|j0|j0|⟨j0,f3⟩|j0|j0|j0
         ·linarith only[q0,j0]
         ·linarith only[q9,j0]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,j6,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,f3,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j0]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
         ·rcases h.zero67plus with j6|j6|j6|j6|⟨j6,f6⟩|j6|j6|j6
          ·linarith only[q0,j6]
          ·linarith only[q9,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,f6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,j6]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q4,j7,j2,q8,f2,g8,ve,vr]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q4,j2,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q4,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q4,j2,q8]
      ·rcases h.zero67 with j2|j2|j2|⟨j2,f4⟩|j2|j2|j2
       ·linarith only[q0,j2]
       ·linarith only[q9,j2]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,erz,q3,q4,q0,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,f4,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
        ·linarith only[q0,q8]
        ·linarith only[q9,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q4,q0,j7,j2,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q4,q0,j7,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q4,q0,q8]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q4,q7]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,rb,ezr,erz,q3,q4,j3]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q4,j3⟩
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,q3,q2,q6,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q2,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q2,q6,j1,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,rb,ez,ezr,q3,q2,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q6,j8]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8,g0⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,q3,q6,q7]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,q3,q2,q6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q4,j3]
   ·rcases h.vCases with q0|⟨q0,q6,j5,f1,f8,g4⟩
    ·rcases h.fix with q1|⟨q1,q7,j1⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
      ·linarith only[h.q.hv.1,ez,kwz,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,ut,q4,q0,q1,q5]
     ·rcases h.uCases with q5|⟨q5,q9,j4,j7,g3⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with j2|j2
       ·linarith only[h.q.hv.1,ez,kwz,q2,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,q4,q0,q1,q5,j2]
      ·rcases h.cash67 with j2|⟨j2,f4⟩
       ·linarith only[q1,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,kwz,q2,q4,q0,q5,j4,f4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,q2,q4,q0,g4,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9,g2⟩|⟨q3,j9,g2⟩|⟨q3,j9⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,uk,cm,hg,ie,q2,q6]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q2,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,j5,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,j5,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q3,q2,q0,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q3,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q3,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,q0,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j4⟩|⟨q5,q9,j4⟩|⟨q5,q9⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q0,q1,q7,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,q3,q4,j5]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q6]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q2,q6]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,q4]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have o9:=h.pay.pos;have t0:=h.q.he.1;have t2:=h.q.hv.1;have t4:=h.q.hc;have t6:=h.q.hi;have t8:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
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
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,hL,q2,q1,q7]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q7,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q7,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,hL,wax0,q0,q7]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q0,q7,j8]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q0,q7,j8]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,hL,q2,q5,q9]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q9,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q9,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,hL,q2,q5,q9]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q1,q9,j7]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q1,q9,j7]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q1,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,q7]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,q7]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,wax1,q0,j8]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,wax1,q0,j8]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax1,q2,q5,q9]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax1,q2,q5,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q1,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax1,q2,q5,q9]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax1,q2,q5,j7]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,wax1,q1,j7]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q1,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,q7]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,q7]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,q2,q1,j8]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q0,q1,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax1,q2,q5,q9]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax1,q2,q5,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q1,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q1,q5,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax1,q2,q5,q9]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax1,q2,q5,j7]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,ie,hs,g0x0,wax1,q2,q0,j7]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,ie,hs,g0x0,q2,q0,q5,j4]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q0,q1,j4]
      ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4,j7⟩|⟨q5,q9,j4⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q0,q1,j4]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,q7]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t0,t6,h.q.hs,h.bi,w1,o9,o6,av,uk,ur,hs,rv,lmu2,g0x0,q2,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,q7]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t0,t6,h.q.hs,h.bi,w1,o9,o6,av,uk,ur,hs,rv,lmu2,g0x0,q2,j1]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q2,q1,q7]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t0,t6,h.q.hs,h.bi,w1,o9,o6,av,uk,ur,hs,rv,lmu,g0x0,q0,j1]
     ·rcases eqn2 with ⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q2,q1,q7]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t0,t6,w4,w6,w1,o9,ut,uv,hg,ie,hs,wax0,q2,q1,j8]
      ·linarith only[t4,t0,t6,h.bi,w1,o9,o6,ut,uk,ur,hs,rv,g0x0,wax0,j1]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·linarith only[t0,t6,t2,t8,w4,w6,w1,o9,o6,av,cm,hs,hL,lmu2,g0x0,y2,q2]
   ·linarith only[t0,t6,h.bi,w1,o9,ut,ur,cm,ie,hk,hs,rv,lmu2,g0x0,y2,q2]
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
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,j3]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases step53 r (57) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,q4,q0]
     ·rcases h.uCases with q1|⟨q1,q7,j1,j8,g0⟩
      ·rcases h.vCases with q5|⟨q5,q9,j4,j7,g3,g1⟩
       ·rcases step53 k (35) with j2|j2
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,q4,q0,q1,j2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,q4,q0,q1,q5,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,q4,q1,q5,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,q4,q7,j1]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,f0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q1|q1
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·rcases h.uCases with q5|⟨q5,q9,j4,j7,g3⟩
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,la,high.eq,wax0,j3,q0,q1,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q0,j4]
     ·rcases h.uCases with q1|⟨q1,q7,j1,j8,g0⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,j3,q0,q1]
      ·rcases step53 r (46) with q5|q5
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q0,j1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,j3,q1,q7,q5]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3⟩|⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3⟩|⟨q2,q4,j3,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6,j5,f1,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (23) with j2|j2
        ·rcases step53 r (42) with q8|q8
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q8]
         ·rcases h.vCases with j0|⟨j0,f3,o1,o2,y6,o3⟩
          ·rcases h.uCases with j6|⟨j6,f6,y4,y9,y8⟩
           ·rcases splitGap53 h.modT (by decide) (22) with f9|f9
            ·rcases step53 p (66) with f7|f7
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,j3,q7,q5,q8,j0,j6,f9,f7]
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,j3,q7,q5,q8,j0,j6,f7,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax1,q2,j3,q7,q5,q8,j0,j6,f9,d10x0]
            ·rcases step53 a (0) with f7|f7
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,q2,j3,q7,q5,j2,q8,j0,j6,f7]
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,j3,q7,q5,j2,q8,j0,j6,f7]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,y4]
          ·linarith only[q0,y6]
        ·rcases step53 r (42) with q8|q8
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q8]
         ·rcases h.vCases with j0|⟨j0,f3,o1,o2,y6,o3⟩
          ·rcases h.uCases with j6|⟨j6,f6,y4,y9,y8⟩
           ·rcases step53 p (30) with f9|f9
            ·rcases step53 b (0) with f7|f7
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q5,q8,f9,d10x0]
              ·rcases step53 T (99) with d11x0|d11x0
               ·rcases step53 p (15) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q7,q5,q8,d11x0,d12x0]
                ·rcases step53 k (52) with d13x0|d13x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d13x0]
                 ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,q7,q5,f9,d10x0,d11x0,d13x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,j3,q7,q8,j0,j6,f7,d10x0,d12x0]
             ·rcases step53 T (99) with d10x0|d10x0
              ·rcases step53 p (15) with d11x0|d11x0
               ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q7,q5,q8,d10x0,d11x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.he.2,h.bi,un,high.eq,g0x0,wax0,q7,q5,f9,f7,d10x0,d12x0]
              ·rcases step53 k (52) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,j3,q7,q5,q8,j0,j6,f7,d11x0]
            ·rcases step53 b (0) with f7|f7
             ·rcases step53 i (0) with d10x0|d10x0
              ·rcases step53 k (53) with d11x0|d11x0
               ·linarith only[lm,high.eq,g0x0,wax0,q5,q8,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,q2,j3,q5,j2,q8,j0,j6,f7,d11x0]
              ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,j3,j2,q8,j0,j6,f9,f7,d10x0]
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,j3,q5,j2,q8,j0,j6,f9,f7]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,y4]
          ·linarith only[un,j2,y6]
       ·rcases h.uCases with j2|⟨j2,f4,g6,g7,o0⟩
        ·rcases step53 p (48) with q8|q8
         ·rcases step53 T (84) with j0|j0
          ·rcases step53 k (53) with j6|j6
           ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q7,q8,j0,j6]
           ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,q7,j2,q8,j0,j6]
          ·rcases step53 k (53) with j6|j6
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f9|f9
            ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q5,j6,f9]
            ·rcases splitGap53 h.modT (by decide) (22) with f7|f7
             ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,q7,j2,j6,f9,f7]
             ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,j2,j6,f9,f7]
           ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,j3,q7,q5,j2,q8,j6]
         ·rcases step53 k (53) with j0|j0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,q7,q5,j2,q8,j0]
          ·rcases h.vCases with j6|⟨j6,f6,y4,y9,y8,o4⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f9|f9
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,j3,q7,q5,j2,j6,f9]
            ·rcases step53 T (91) with f7|f7
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ya,g0x0,wax0,wax1,j3,q7,q5,j2,j0,j6,f9,f7]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ya,g0x0,wax0,wax1,j3,q5,j2,j0,j6,f9,f7]
           ·linarith only[q0,y8]
        ·rcases step53 k (53) with q8|q8
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q5,q8,j0]
          ·rcases step53 r (44) with j6|j6
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,q5,j0,j6]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,q7,q8,j6]
         ·rcases step53 r (44) with j0|j0
          ·linarith only[hg,high.eq,wax0,g6,q8,j0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with j6|j6
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,j3,q7,j2,q8,j0,j6]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,j3,q7,j2,q8,j6]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
      ·rcases step53 r (42) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q5]
       ·rcases h.vCases with j2|⟨j2,f4,g6,g7,o0,o5⟩
        ·rcases step53 p (158) with q8|q8
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q6,f1,q1,q8]
         ·rcases step53 k (53) with j0|j0
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,j5,q1,q5,j2,q8,j0]
          ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,q2,j3,q0,f1,q1,q5,j2,j0]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q1,j2,f4]
      ·rcases h.vCases with q5|⟨q5,q9,j4,j7,g3,g1⟩
       ·rcases h.highCash64 high with ⟨j2,f4⟩|j2|⟨j2,f4,g6,g7⟩|⟨j2,f4,g6,g7⟩
        ·linarith only[q0,j2]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,f1,q1,q5,j2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
         ·linarith only[ay,f4,q8]
         ·rcases step53 p (189) with j0|j0
          ·linarith only[h.q.hc,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,j3,q0,q6,q1,q5,g7,j0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,q6,q5,f4,j0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,q6,q1,q5,g6,g7]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,j3,f1,q1,q5,q9,g1]
     ·rcases h.vCases with q1|⟨q1,q7,j1,j8,g0,y5⟩
      ·rcases step53 k (53) with q5|q5
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q6,q1,q5]
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q0,j5,f1,q1,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q7]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,j3,q0,q6,f1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,j3,q0,q6,f1]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4,j3,f0,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
        ·rcases splitGap53 h.modT (by decide) (55) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,q6,q7,q5,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,q7,q5,j2]
        ·rcases h.uCases with j2|⟨j2,f4,g6,g7,o0⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,q6,q7,q5,j2]
         ·rcases step53 k (69) with q8|q8
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,q6,q7,q5,q8]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,eq7,q6,q7,j2,g6,q8]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,q2,q4,f0,q6,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,q2,q4,j3,f0,q6,q1]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases h.vCases with q1|⟨q1,q7,j1,j8,g0,y5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,q2,q4,f0,q6,q1]
       ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q1,q7]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q2,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q2,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0⟩|⟨q2,q4,j3,f0,f5⟩|⟨q2,q4,j3,f0,f5⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩|⟨q1,q7,j1,j8⟩|⟨q1,q7,j1⟩|⟨q1,q7,j1,_⟩|⟨q1,q7⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,q6,q7]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,ge8,q2,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,ge8,q2,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q2,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q2,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y2,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y2,q2,q4]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,f8⟩|⟨q0,q6,j5,f1,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,q2,q7]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y2,q2,q0,q6,f1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,g0x1,y2,q2,q0,q6,f1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q2,q0,q6,f1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q2,q0,q6,f1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q2|⟨q2,q4,j3⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y2,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,lm,high.eq,high.w2,g0x0,g0x1,y2,q2,q4]
   ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
