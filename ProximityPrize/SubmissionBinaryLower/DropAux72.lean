import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payDrop72x566b0r2:MixRules62 .aux 512 ⟨28483374605,24370909273,-39999997000,8705776228,15698283608,-24404059436,-648720163,0,40000000000,40000000120,598568751,1385242775,-14010769711,40000000010,1061478717,1133473909,54060014⟩ 391859546:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q9,g4,g7⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
  ·rcases mix with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q2,q9,g4,g7,j9]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q2,q9,g4,g7,j9,g3]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,q2,q9,q6,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.pay.floor,re,ur,ezr,erz,az,hz.hw,q2,q9,q6,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ezr,erz,az,hz.hw,q2,q9,q5,q4,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,re,ezr,erz,az,hz.hw,q2,q9,q5,q4,q7,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,re,ut,ez,q2,q9,q5,q1,q6,q0,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.limit,re,ut,ez,q2,q9,q5,q1,q6,q0,q7,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.bi,h.cz,h.pay.pole.1,q2,q9,q5,q6,q0,q4,f4,ve,vr,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,q2,q9,q5,q6,q0,q4,f4,ve,vr,q7,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,q7⟩|q3|q3|q3
      ·linarith only[q1,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j2,j7,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q1,q4,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q9,q1,j2,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q4,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,q2,q9,q1,j7,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·rcases h.zero66 with q3|q3|q3|q3
      ·linarith only[q1,q3]
      ·linarith only[q6,q3]
      ·rcases h.vCases with j3|⟨j3,f1,f6,g0,y0,g8⟩
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·rcases h.zero67 with f0|f0|f0|⟨f0,g5⟩|f0|f0|f0
         ·linarith only[q1,f0]
         ·linarith only[q6,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q4,j3,j4,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q4,q3,j3,j4,g5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q4,q3,j3,j4,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q4,q3,j3,j4,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q4,q3,j3,j4,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q4,j3,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q9,q1,j7,q4,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q4,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q4,j4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j3
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q4,q3,j3,f1,g8,vr,vw]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j7,q4,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j7,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q9,q1,j2,j7,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,q2,q9,q1,j2,j7,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·rcases h.zero67 with j3|j3|j3|⟨j3,f1⟩|j3|j3|j3
       ·linarith only[q1,j3]
       ·linarith only[q6,j3]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q0,q7,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q0,q7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q0,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q1,j7,q0,q7,f1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q0,q7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q0,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j3]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q1,j7,q0,q7,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q0,q7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q0,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q1,j7,q0,q7,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q0,q7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q0,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,re,ut,ue,ez,q2,q9,q5,q1,j7,q0,q7,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·rcases h.zero67 with j3|j3|j3|⟨j3,f1⟩|j3|j3|j3
       ·linarith only[q1,j3]
       ·linarith only[q6,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,j3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,q2,q9,q5,j7,q0,q4,f4,ve,vr,q7,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·rcases h.zero67 with j3|j3|j3|⟨j3,f1⟩|j3|j3|j3
       ·linarith only[q1,j3]
       ·linarith only[q6,j3]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q2,q9,q1,j7,q0,q7,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q0,q7,j4,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q9,q1,j7,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q0,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q1,j7,q0,q7,f1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q0,q7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q0,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j3]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q1,j7,q0,q7,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q0,q7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q0,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f5⟩|j4|j4|j4
        ·linarith only[q1,j4]
        ·linarith only[q6,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q1,j7,q0,q7,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,q0,q7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q9,q1,j7,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q0,q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q9,q1,q7,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,re,ut,ue,ez,q2,q9,q5,q1,j7,q0,q7,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·rcases h.zero67 with j3|j3|j3|⟨j3,f1⟩|j3|j3|j3
       ·linarith only[q1,j3]
       ·linarith only[q6,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j7,q0,q4,f4,ve,vr,q7,j3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,q2,q9,q5,j7,q0,q4,f4,ve,vr,q7,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,q2,q9,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ezr,erz,az,hz.hw,q2,q9,q5,q4,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,re,ut,ez,q2,q9,q5,q1,q6,q0,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,q5,q6,q0,q4,f4,ve,vr,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,j7,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j7,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q9,q1,j2,j7,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,re,ut,ue,ez,q2,q9,q5,q1,j7,q0,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,q5,j7,q0,q4,f4,ve,vr,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,re,ut,ue,ez,q2,q9,q5,q1,j7,q0,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,q5,j7,q0,q4,f4,ve,vr,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
  ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,q2,q9,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ezr,erz,az,hz.hw,q2,q9,q5,q4,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,re,ut,ez,q2,q9,q5,q1,q6,q0,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,q5,q6,q0,q4,f4,ve,vr,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q1,j7,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j7,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q9,q1,j2,j7,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,re,ut,ue,ez,q2,q9,q5,q1,j7,q0,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,q5,j7,q0,q4,f4,ve,vr,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
    ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
     ·rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,re,ut,ue,ez,q2,q9,q5,q1,j7,q0,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases mix with ⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8,f7⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,q5,j7,q0,q4,f4,ve,vr,q7]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
  ·rcases mix with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
    ·rcases h.fix with q0|⟨q0,q4,q8⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,q2,q3]
      ·rcases h.zeros60 with ⟨j3,f1⟩|⟨j3,f1⟩|⟨j3,f1,f6,g0⟩|⟨j3,f1,f6,g0⟩|⟨j3,f1,f6,g0⟩|⟨j3,f1,f6,g0⟩|⟨j3,f1,f6,g0⟩
       ·linarith only[q0,j3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
        ·rcases step53 r (128) with f0|f0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,q9,q5,j1,j5,q1,q0,q3,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,q9,q5,j1,j5,q1,q0,f1,j4,f0]
        ·rcases step53 w (0) with f0|f0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,q9,q5,j1,j5,q1,q0,q3,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,q2,q9,j1,j5,q0,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,q2,q9,j1,j5,q1,q0,f1,f6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,q2,q9,j1,j5,q1,q0,f1,f6,g0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,q2,q9,j1,j5,q1,q0,f1,f6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,q2,q9,j1,j5,q1,q0,f1,f6,g0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,ut,ez,q2,q9,j1,j5,q1,q0,f1,f6,g0]
     ·rcases h.uCases with q3|⟨q3,q7,j0,j8,f7⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with j3|j3
       ·linarith only[h.q.hv.1,ez,kwz,q2,j3]
       ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
        ·linarith only[q0,q3,j4]
        ·rcases step53 w (0) with f0|f0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,kwz,q9,q5,j1,j5,q1,q3,j3,j4,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ez,q2,q9,j1,j5,q3,j4,f0]
      ·rcases h.cash67 with j3|⟨j3,f1⟩
       ·linarith only[q0,j3]
       ·rcases splitGap53 h.q.hp (by decide) (63) with j4|j4
        ·linarith only[h.q.hv.1,ez,kwz,q2,j4]
        ·rcases step53 T (10) with f0|f0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,uk,q2,q9,j1,j5,q1,q3,j0,f1,j4,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,q9,q5,j1,j5,q1,j4,f0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q0|⟨q0,q4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q9,j1,j5,q1,j7,f9,ve,q0]
     ·rcases splitGap53 h.q.hp (by decide) (64) with q3|q3
      ·linarith only[q2,q1,ve,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q9,q5,j1,j5,q1,f9,q0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q9,j1,j5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q9,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,g4⟩|⟨q2,q9,g4⟩|⟨q2,q9⟩
  ·rcases hf with q5|q5
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,uk,cm,hg,ie,q9,q5,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q9,q5,q1,j2]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q2,q9,q5,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,q2,q9,q5,j2]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
  ·rcases hf with q5|q5
   ·rcases h.far1 hg more q2 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,q2,q9,q5,q1,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,q2,q9,q5,q1,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,q2,q9,q5,q0,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,q2,q9,q5,q0,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
   ·rcases h.far1 hg more q2 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,q2,q9,q5,q1,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,q2,q9,q5,q1,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,q2,q9,q5,q0,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,q2,q9,q5,q0,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
  ·rcases id hp with q5|⟨q5,j1⟩|q5
   ·linarith only[q2,q5]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q6]
    ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,her,q2,g4,j1,j2]
    ·linarith only[q5,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[q5,q6]
    ·linarith only[q5,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,her,hw,g4,q5,q6]
  ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
   ·linarith only[q2,q5]
   ·linarith only[q2,j1]
   ·linarith only[q2,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,her,hw,q2,g4,j1]
  ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
   ·linarith only[q2,q5]
   ·linarith only[q2,j1]
   ·linarith only[q2,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,her,hw,q2,q9,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w1:=h.bi;have w3:=h.b0;have w4:=h.so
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
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,hL,hX,wax1,q5,q0,q4]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,q1,q4,q8,j6]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,q1,q4,q8,j6]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,q1,q0,q4,q8]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q1,q4]
      ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,wax0,wax1,q1,q4,q8,j6]
      ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,wax0,wax1,q1,q4,q8,j6]
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,q1,q0,q4,q8]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,hL,hX,wax1,q5,q3,q7]
       ·linarith only[t3,o9,t5,w4,w0,o8,o5,un,av,hg,ie,hk,hs,wax0,wax1,q0,q7,j0,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,q0,q7,j0,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,q0,q3,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,hL,hX,wax1,q5,q3,q7]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,q0,q7,j0,j8]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,q0,q7,j0,j8]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,q0,q3,q7,j0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,q1,q0,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,q1,q0,q7,j0]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax1,wax2,wax3,q5,q0,q4]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax1,wax2,wax3,q5,q0,j6]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax3,q1,q8,j6]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax3,q1,q0,q4,q8]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,o9,t5,w4,w0,o8,o5,un,av,hg,ie,hk,hs,wax1,wax2,wax3,q5,q0,q4]
      ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1,j6]
      ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q1,q8,j6]
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax3,q1,q0,q4,q8]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,wax1,wax2,wax3,q5,q3,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax3,q0,j0,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax3,q0,q3,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax1,wax2,wax3,q5,q3,j8]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0,j0,j8]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax3,q0,q3,q7,j0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax3,q1,q0,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax3,q1,q0,q7,j0]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax1,wax2,wax3,q5,q0,q4]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax1,wax2,wax3,q5,q0,j6]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax1,wax2,wax3,q5,q0,j6]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax3,q1,q0,q4,q8]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax1,wax2,wax3,q5,q3,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,ie,hk,g0x0,wax1,wax2,wax3,q5,q0,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,ie,hk,g0x0,wax3,q5,q0,q3,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q4,q3]
       ·linarith only[hg,q4,q3]
       ·linarith only[hg,q4,q3]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax3,q1,q0,q7,j0]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,t5,w1,w4,w0,o8,um,ut,uv,hg,ie,hk,wax1,wax2,wax3,q5,q3,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax3,q0,q3,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax1,wax2,wax3,q5,q3,j8]
       ·rcases step53 w (170) with j3|j3
        ·rcases h.vCases with j4|⟨j4,f5,y1,y3,y4,y5⟩
         ·rcases h.fix with f0|⟨f0,g5,y6⟩
          ·linarith only[t3,o9,w1,w0,o8,ut,ie,hk,g0x0,wax1,wax2,wax3,q5,q1,j8,j3,j4,f0]
          ·rcases h.cash67 with f3|⟨f3,g6⟩
           ·linarith only[f0,f3]
           ·rcases step53 T (9) with g1|g1
            ·rcases splitGap53 h.modT (by decide) (1) with g2|g2
             ·linarith only[t3,o9,t5,w1,w0,um,av,hk,g0x0,wax1,wax2,wax3,q5,q1,j8,j3,j4,g6,g2]
             ·linarith only[t3,o9,w1,w0,o8,ie,hk,g0x0,wax1,wax2,wax3,q5,q1,j8,j3,j4,g1,g2]
            ·linarith only[t3,o9,w1,w0,o8,um,ie,hk,g0x0,wax1,wax2,wax3,q5,q1,j8,j3,j4,g1]
         ·have vr:=hv j4
          rcases splitGap53 h.q.hp (by decide) (127) with f0|f0
          ·linarith only[h.q.he.2,h.q.hv.2,q5,q1,j4,f0]
          ·linarith only[t3,t5,w1,w0,o8,o5,ie,hk,g0x0,wax1,wax2,wax3,j8,j3,j4,y5,f0]
        ·rcases step53 k (85) with j4|j4
         ·rcases step53 e (0) with f0|f0
          ·linarith only[h.q.hv.1,w3,w4,ie,j3,j4,f0]
          ·linarith only[t3,h.q.hv.2,w3,w4,w0,o8,ut,uv,hk,g0x0,wax1,wax2,wax3,q5,q1,j8,j3,f0]
         ·linarith only[t3,t5,w1,w4,w0,o8,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,j8,j3,j4]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,ie,hk,g0x0,wax3,q5,q1,q3,q7,j0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax3,q1,q0,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax3,q1,q0,q7,j0]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax2,q5,q0,q4]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,o9,t5,h.q.hr,w3,w4,w0,o8,o5,un,av,hg,hk,rv,lmu2,xmu2,wax2,q5,q8]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax2,q5,q0,q4]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,o5,un,av,hg,ie,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,o9,t5,h.q.hr,w3,w4,w0,o8,o5,un,av,hg,hk,rv,lmu2,xmu2,wax2,q5,q8]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,q4]
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,o9,t5,h.q.hr,w3,w4,w0,o8,o5,un,av,hg,hk,rv,lmu,xmu,wax2,q1,q8]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,q4]
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,o9,t5,w1,w4,w0,o8,ut,ur,ie,hk,rv,g0x0,wax0,wax1,wax2,q8]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q5|q5
   ·rcases nu with q1|q1
    ·linarith only[o9,t5,h.q.ha,w3,w4,w0,o8,o5,av,cm,ie,hs,hX,lmu2,xmu2,g0x0,y2,y,q5,q1]
    ·linarith only[o9,t5,w3,w4,w0,o8,o5,un,av,cm,ie,hk,lmu2,xmu2,lmu,g0x0,y2,y,q5,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[o9,t5,w3,w4,w0,o8,o5,un,av,cm,ie,hs,lmu,xmu,g0x0,y2,y,q5,q1,q0]
     ·linarith only[o9,t5,w1,w4,w0,o8,ut,uv,cm,ie,hk,lmu2,xmu2,g0x0,y2,y,q5,q1,q0]
    ·rcases nu with q0|q0
     ·linarith only[o9,t5,w3,w4,w0,o8,o5,un,av,cm,ie,hs,rv,lmu,xmu,g0x0,y2,y,q6,q0]
     ·linarith only[o9,t5,w1,w4,w0,o8,ut,ur,cm,ie,hk,rv,xmu2,g0x0,y2,y,q1,q6,q0]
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
   ·rcases extra with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,j1]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,j9]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases step53 r (358) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (178) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q0]
     ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
      ·rcases h.uCases with q3|⟨q3,q7,j0,j8,f7⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with j3|j3
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,j5,q1,q0,q3,j3]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,j5,q0,q3,j3]
       ·rcases step53 k (333) with j3|j3
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,wax2,j5,q7,j0,j3]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,j5,q0,q7,j0,j3]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q3|q3
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q4,j6,q3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j5,q0,q4,f4,q3]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1,j5,j9,g3⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q5,q1]
     ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q8]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
      ·rcases step53 p (1653) with q3|q3
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j1,j9,q0,q3]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hg,high.eq,high.w2,wax0,wax1,wax2,q5,j5,j2,q0,q3]
      ·rcases h.vCases with q3|⟨q3,q7,j0,j8,f7,g9⟩
       ·rcases step53 p (1679) with j3|j3
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,j2,q0,q3,j3]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j2,q0,q3,j3]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j9,j2,q0,q3,q7,g9]
     ·linarith only[wax0,q1]
    ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
     ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,q1,q8]
      ·linarith only[wax0,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q6]
    ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,j2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,j2]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1,j5,j9,g3⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q4]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q5,j1,j9,q6]
     ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
      ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q5,j1,j9,q1,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q6]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j1,j9,q6]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j1,j9,q6]
    ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1,j5,j9,g3⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q4]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,q5,j1,j9,q6]
     ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
      ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q5,j1,j9,q1,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q6]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j1,j9,q6]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j1,j9,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2]

theorem payDrop72x566b1r1:MixRules62 .aux 512 ⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩ 484172930:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q9,g4,g7⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
  ·rcases mix with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,re,un,yn,ezr,erz,q2,q9,g4,g7,j9]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,h.oddLimit,re,un,yn,ezr,erz,q2,q9,g4,g7,j9,g3]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
  ·rcases h.zeros60 with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ezr,erz,az,q2,q9,q5,q6,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ezr,erz,az,q2,q9,q5,q6,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,re,ut,rb,ez,q2,q9,q5,j1,q1,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.limit,re,ut,rb,ez,q2,q9,q5,j1,q1,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q2,q9,j1,q1,q6,f9,ve,vr,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,rb,q2,q9,j1,q1,q6,f9,ve,vr,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q5,q0]
     ·linarith only[j1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j5,j9,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q5,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,ezr,erz,q2,q9,j5,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q9,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q9,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,ut,ez,ezr,erz,q2,q9,q5,j9,q6,j2]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q5,q0]
     ·linarith only[j1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j9,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q5,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j9,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j9,q6,j2]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j5,j9,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.pole.1,un,ezr,erz,q2,q9,j5,j9,q6,j2]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,q7⟩|q3|q3|q3
      ·linarith only[q5,q3]
      ·linarith only[j1,q3]
      ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f1⟩|j3|j3|j3
       ·linarith only[q5,j3]
       ·linarith only[j1,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q5,j9,q1,q4,q3,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q9,q5,q1,q4,f1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q2,q9,q5,j9,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q9,q5,q1,q4,j3]
      ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f1⟩|j3|j3|j3
       ·linarith only[q5,j3]
       ·linarith only[j1,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q5,q1,q4,q3,q7,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q5,j9,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q2,q9,q5,q1,q4,j3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q5,j9,q1,q4,q3]
      ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f1⟩|j3|j3|j3
       ·linarith only[q5,j3]
       ·linarith only[j1,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q5,j9,q1,q4,q3,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q5,j9,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q2,q9,q5,q1,q4,j3]
      ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f1⟩|j3|j3|j3
       ·linarith only[q5,j3]
       ·linarith only[j1,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q5,j9,q1,q4,q3,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q9,q5,j9,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q2,q9,q5,q1,q4,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q9,q5,q1,q4,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.limit,re,ut,ez,erz,q2,q9,q5,j9,q1,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j9,q1,q6,f9,ve,vr,vw,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,q2,q9,j9,q1,q6,f9,ve,vr,vw,q4,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[q5,q0]
     ·linarith only[j1,q0]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,q7⟩|q3|q3|q3
      ·linarith only[q5,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j9,q6,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q5,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q9,q6,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,ezr,erz,q2,q9,j9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q2,q9,q6,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,q7⟩|q3|q3|q3
      ·linarith only[q5,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j9,q6,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q5,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ezr,erz,q2,q9,j9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j9,q6,q0]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,q7⟩|q3|q3|q3
      ·linarith only[q5,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j9,q6,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q5,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,q7⟩|q3|q3|q3
      ·linarith only[q5,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q2,q9,j9,q6,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q5,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q9,q6,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j9,q6,j2]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
  ·rcases h.zeros60 with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ezr,erz,az,q2,q9,q5,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,re,ut,rb,ez,q2,q9,q5,j1,q1,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q2,q9,j1,q1,q6,f9,ve,vr,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q5,j9,q6]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j9,q6]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j5,j9,q6]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q9,q5,j9,q1,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j9,q1,q6,f9,ve,vr,vw,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j9,q6]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
  ·rcases h.zeros60 with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ezr,erz,az,q2,q9,q5,q6,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,re,ut,rb,ez,q2,q9,q5,j1,q1,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q2,q9,j1,q1,q6,f9,ve,vr,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,q2,q9,q5,j9,q6]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j9,q6]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q9,j5,j9,q6]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
    ·rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q9,q5,j9,q1,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases mix with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6,f2⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q9,j9,q1,q6,f9,ve,vr,vw,q4]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
   ·rcases mix with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2,j7,f8⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q9,j9,q6]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
  ·rcases mix with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·linarith only[q2,q5]
   ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
     ·rcases h.uCases with q3|⟨q3,q7,j0,j8,f7⟩
      ·rcases h.zeros60 with ⟨j3,f1⟩|⟨j3,f1⟩|⟨j3,f1,f6,g0⟩|⟨j3,f1,f6,g0⟩|⟨j3,f1,f6,g0⟩|⟨j3,f1,f6,g0⟩|⟨j3,f1,f6,g0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
        ·linarith only[q3,j3,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,q9,q5,j1,j5,q1,q0,q3,j4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
        ·rcases step53 r (128) with f0|f0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q9,j1,j5,q1,q0,q3,f0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,q9,q5,j1,j5,q1,q3,f1,j4,f0]
        ·rcases step53 w (0) with f0|f0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q9,q5,j1,j5,q1,q0,q3,f0]
         ·rcases step53 k (0) with f3|f3
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,q2,q9,j1,j5,q3,f0,f3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q9,j1,j5,q1,q3,f0,f3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,h.pay.floor,ez,q2,q9,j1,j5,q1,q3,f1,f6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,q2,q9,j1,j5,q1,q3,f1,f6,g0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,h.pay.floor,ez,q2,q9,j1,j5,q1,q3,f1,f6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,q2,q9,j1,j5,q1,q3,f1,f6,g0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,q2,q9,j1,j5,q1,q3,f1,f6,g0]
      ·rcases h.fix with j3|⟨j3,f1,f6⟩
       ·linarith only[q7,j3]
       ·rcases h.cash67 with j4|⟨j4,f5⟩
        ·linarith only[q7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,uk,ez,q2,q9,j1,j5,q1,q0,q3,j0,f6,f5]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q0|⟨q0,q4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q9,j1,j5,q1,j7,f9,ve,q0]
     ·rcases splitGap53 h.q.hp (by decide) (64) with q3|q3
      ·linarith only[q2,q1,ve,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q9,q5,j1,j5,q1,f9,q0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q9,j1,j5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q9,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,g4⟩|⟨q2,q9,g4⟩|⟨q2,q9⟩
  ·rcases hf with q5|q5
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uk,cm,hg,q9,q5,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q9,q5,q1,j2]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q2,q9,q5,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,q2,q9,q5,j2]
    ·linarith only[q2,q1]
    ·linarith only[q2,q1]
  ·rcases hf with q5|q5
   ·rcases h.far1 hg more q2 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,q2,q9,q5,q1,q8]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,q2,q9,q5,q1,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,q2,q9,q5,q0,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,q2,q9,q5,q0,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
   ·rcases h.far1 hg more q2 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·rcases step53 r (564) with q3|q3
      ·rcases h.vCases with j3|⟨j3,f1,f6,g0,y0,g8⟩
       ·rcases step53 k (229) with j4|j4
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q2,q5,j4]
        ·rcases step53 b (0) with f0|f0
         ·rcases step53 k (230) with f3|f3
          ·rcases step53 i (0) with g1|g1
           ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,q2,q5,f3,g1]
           ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.cz,h.pay.pos,ut,av,cm,hg,q2,q9,q5,q1,q8,j3,j4,f0,g1]
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pos,ut,av,cm,hg,q2,q9,q5,q1,q8,j3,f0,f3]
         ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,cm,hg,q2,q9,q5,q1,q8,j3,j4,f0]
       ·linarith only[hg,q2,q5,q3,f1,g0]
      ·rcases h.bucket hg with j3|⟨j3,f1⟩|⟨j3,f1⟩|⟨j3,f1⟩
       ·rcases step53 k (232) with j4|j4
        ·rcases h.vCases with f0|⟨f0,g5,y6,y8,o1,o2⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,q2,q9,q1,q8,q3,j3,f0]
         ·linarith only[q2,q3,j4,y8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,av,q2,q9,q5,q1,q8,q3,j3,j4]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q9,q5,q1,q8,j3,f1]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q9,q5,q1,q8,j3,f1]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q9,q5,q1,q8,j3,f1]
     ·linarith only[q2,q0]
     ·linarith only[q2,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q9,q5,q1,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q9,q5,q0,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j0⟩|⟨q3,q7,j0⟩|⟨q3,q7⟩
      ·linarith only[q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,q2,q9,q5,q0,q4,j0]
      ·linarith only[q2,q3]
      ·linarith only[q2,q3]
  ·rcases id hp with q5|⟨q5,j1⟩|q5
   ·linarith only[q2,q5]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q6]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,gr,her,q2,g4,j1,j2]
    ·linarith only[q5,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[q5,q6]
    ·linarith only[q5,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,g4,q5,q6]
  ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
   ·linarith only[q2,q5]
   ·linarith only[q2,j1]
   ·linarith only[q2,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q2,g4,j1]
  ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
   ·linarith only[q2,q5]
   ·linarith only[q2,j1]
   ·linarith only[q2,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q2,q9,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w1:=h.bi;have w4:=h.so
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
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,hL,hX,wax1,q5,q0,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,q1,q4,q8,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,q1,q4,q8,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hk,wax0,wax1,q1,q0,q4,q8]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,hL,hX,wax0,wax1,q1,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,q1,q4,q8,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,q1,q4,q8,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,uv,hg,hk,wax0,wax1,q1,q0,q4,q8]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,hL,hX,wax1,q5,q3,q7]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hk,wax0,wax1,q0,q7,j0,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,q0,q7,j0,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,q0,q3,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,hL,hX,wax1,q5,q3,q7]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,q0,q7,j0,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,q0,q7,j0,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,q0,q3,q7,j0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,q1,q0,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,q1,q0,q7,j0]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax1,wax2,wax3,q5,q0,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax1,wax2,wax3,q5,q0,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,wax3,q1,q8,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hk,wax0,wax3,q1,q0,q4,q8]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hk,wax1,wax2,wax3,q5,q0,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q1,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,wax3,q1,q8,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,uv,hg,hk,wax0,wax3,q1,q0,q4,q8]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax1,wax2,wax3,q5,q3,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,wax3,q0,j0,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax3,q0,q3,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax1,wax2,wax3,q5,q3,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,wax3,q0,j0,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax3,q0,q3,q7,j0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax3,q1,q0,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax3,q1,q0,q7,j0]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax1,wax2,wax3,q5,q0,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax1,wax2,wax3,q5,q0,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax1,wax2,wax3,q5,q0,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hk,wax0,wax3,q1,q0,q4,q8]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax1,wax2,wax3,q5,q3,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hs,g0x0,wax1,wax2,wax3,q5,q0,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hs,g0x0,wax3,q5,q0,q3,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q4,q3]
       ·linarith only[hg,q4,q3]
       ·linarith only[hg,q4,q3]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax3,q1,q0,q7,j0]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax1,wax2,wax3,q5,q3,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,wax2,wax3,q0,j8]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax3,q0,q3,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax1,wax2,wax3,q5,q3,q7]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax1,wax2,wax3,q5,q3,j8]
       ·rcases splitGap53 h.q.hp (by decide) (127) with j3|j3
        ·rcases h.cash67 with j4|⟨j4,f5⟩
         ·linarith only[t3,t0,t2,w1,w4,w0,o8,ut,hk,g0x0,wax1,wax2,wax3,q5,q1,j8,j3,j4]
         ·rcases step53 w (170) with f0|f0
          ·linarith only[t3,t0,t2,w1,w0,um,av,hk,g0x0,wax1,wax2,wax3,q5,q1,j8,j3,j4,f5,f0]
          ·linarith only[t3,t0,t1,t2,w4,w0,o8,um,hk,g0x0,wax1,wax2,wax3,j8,j3,j4,f0]
        ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hk,g0x0,wax1,wax2,wax3,j8,j3]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hk,g0x0,wax3,q5,q1,q3,q7,j0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax3,q1,q0,q7,j0]
      ·rcases eqn2 with ⟨q3,q7⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0,j8⟩|⟨q3,q7,j0⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax3,q1,q0,q7,j0]
   ·rcases nu2 with q5|q5
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hk,wax0,wax1,wax2,q5,q0,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,t0,t5,w1,w4,w0,o8,o5,ut,av,ue,hk,rv,lmu2,xmu2,g0x0,wax2,q5,q8]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,wax2,q5,q0,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,un,av,hg,hs,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,t0,t5,w1,w4,w0,o8,o5,ut,av,ue,hk,rv,lmu2,xmu2,g0x0,wax2,q5,q8]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,uv,hg,hk,wax0,wax1,wax2,q5,q0,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,uv,hg,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,o5,uv,hg,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,t0,t5,w1,w4,w0,o8,o5,ut,av,ue,hk,rv,lmu,xmu,g0x0,wax2,q1,q8]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,wax2,q5,q0,q4]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,wax2,q5,q0,j6]
      ·linarith only[t3,t0,t5,t2,w1,w4,w0,o8,ut,uv,hg,hk,wax0,wax1,wax2,q5,q0,j6]
      ·rcases h.vCases with q3|⟨q3,q7,j0,j8,f7,g9⟩
       ·rcases nearDiv53 nuq2 with j3|⟨j3,f1⟩
        ·linarith only[t3,t0,t2,w1,w4,w0,o8,um,ut,hk,g0x0,wax0,wax1,wax2,q5,q8,q3,j3]
        ·rcases nearDiv53 nuq with j4|⟨j4,f5⟩
         ·linarith only[t3,t0,t2,w1,w4,w0,o8,um,ut,hk,g0x0,wax0,wax1,wax2,q1,q8,q3,j4]
         ·rcases step53 w (0) with f0|f0
          ·linarith only[t3,t5,w1,w0,o8,h.oddLimit,re,ut,ue,yn,hk,g0x0,wax0,wax1,wax2,q8,q3,f0]
          ·rcases h.uCases with f3|⟨f3,g6,y9,o3,o4⟩
           ·rcases step53 b (0) with g1|g1
            ·rcases step53 k (0) with g2|g2
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[t1,h.b0,w4,f0,g2,d10x0]
              ·linarith only[t3,t0,w4,w0,o8,o5,re,hk,g0x0,wax0,wax1,wax2,q8,q3,f3,g1,d10x0]
             ·linarith only[t3,t0,t5,w0,o8,o5,hk,g0x0,wax0,wax1,wax2,q8,q3,f0,f3,g1,g2]
            ·rcases step53 w (1) with g2|g2
             ·linarith only[t3,w1,w0,o8,o5,re,ie,hk,g0x0,wax0,wax1,wax2,q8,q3,f3,g1,g2]
             ·linarith only[t3,t0,t1,t2,w1,w4,w0,o8,o5,hk,g0x0,wax0,wax1,wax2,q8,f3,g2]
           ·rcases h.cash67 with g1|⟨g1,o0⟩
            ·linarith only[g6,g1]
            ·linarith only[t3,t0,t2,w1,w0,uk,ur,hk,g0x0,wax0,wax1,wax2,q8,q3,f3,g6,y9,o0]
       ·have vr:=hv q3
        rcases nearDiv53 nuq2 with j3|⟨j3,f1⟩
        ·linarith only[t3,t0,t2,w1,w4,w0,o8,o5,hk,g0x0,wax0,wax1,wax2,q5,q8,q3,g9,j3]
        ·rcases nearDiv53 nuq with j4|⟨j4,f5⟩
         ·linarith only[t3,t0,t2,w1,w4,w0,o8,o5,hk,g0x0,wax0,wax1,wax2,q1,q8,q3,g9,j4]
         ·rcases splitGap53 h.q.hp (by decide) (0) with f0|f0
          ·linarith only[t0,vr,f0]
          ·rcases step53 k (2) with f3|f3
           ·linarith only[t5,ie,hk,q3,j8,f0,f3]
           ·linarith only[t3,t0,t5,w1,w0,o8,o5,hk,g0x0,wax0,wax1,wax2,q8,q3,g9,f0,f3]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q5|q5
   ·rcases nu with q1|q1
    ·linarith only[t0,t5,t2,w1,w4,w0,o8,o5,un,av,cm,hk,rv,lmu2,xmu2,g0x0,y2,y,q5,q1]
    ·linarith only[t0,t5,t2,w1,w4,w0,o8,o5,un,av,cm,hk,rv,lmu2,xmu2,g0x0,y2,y,q5,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[t0,t5,t2,w1,w4,w0,o8,o5,un,av,cm,hk,lmu,xmu,g0x0,y2,y,q5,q1,q0]
     ·linarith only[t0,t5,t2,w1,w4,w0,o8,ut,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,q5,q1,q0]
    ·rcases nu with q0|q0
     ·linarith only[t0,t5,w1,w4,w0,o8,o5,un,av,ue,cm,hk,rv,lmu,xmu,g0x0,y2,y,q6,q0]
     ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
      ·linarith only[g0x0,q3]
      ·linarith only[t0,t5,w1,w4,w0,o8,ut,uv,ue,hk,rv,xmu2,g0x0,y2,y,q1,q6,q0,q7]
      ·rcases h.vCases with j3|⟨j3,f1,f6,g0,y0,g8⟩
       ·rcases h.uCases with j4|⟨j4,f5,y1,y3,y4⟩
        ·rcases nearDiv53 nuq with f0|⟨f0,g5⟩
         ·linarith only[t0,t2,w1,w4,w0,o8,o5,hk,xmu2,y2,y,q1,q6,q0,q3,q7,j3,j4,f0]
         ·rcases step53 w (0) with f3|f3
          ·linarith only[t5,w1,w0,o8,o5,h.oddLimit,re,yn,hk,xmu,y2,y,q6,q3,q7,j3,j4,f0,g5,f3]
          ·rcases step53 b (0) with g1|g1
           ·rcases step53 k (0) with g2|g2
            ·rcases step53 i (0) with d10x0|d10x0
             ·linarith only[t1,h.b0,w4,f3,g2,d10x0]
             ·linarith only[t0,w4,w0,o8,o5,re,hk,xmu,y2,y,q6,q3,q7,j3,j4,f0,g5,g1,d10x0]
            ·linarith only[t0,t5,w0,o8,o5,hk,xmu,y2,y,q6,q3,q7,j3,j4,f0,g5,f3,g1,g2]
           ·rcases step53 w (1) with g2|g2
            ·linarith only[w1,w0,o8,o5,re,ie,hk,xmu,y2,y,q6,q3,q7,j3,j4,f0,g5,g1,g2]
            ·linarith only[t0,t1,t2,w1,w4,w0,o8,o5,hk,xmu,y2,y,q6,q3,q7,j4,f0,g5,g2]
        ·rcases nearDiv53 nuq with f0|⟨f0,g5⟩
         ·linarith only[t0,t2,w1,w4,w0,o8,um,hk,xmu2,y2,y,q1,q6,q0,q3,q7,j3,f5,f0]
         ·rcases h.cash67 with f3|⟨f3,g6⟩
          ·linarith only[f5,f3]
          ·linarith only[t0,t2,w1,w0,uk,ur,hk,xmu,y2,y,q6,q3,q7,j3,j4,f5,y1,f0,g5,g6]
       ·have vr:=hv j3
        rcases nearDiv53 nuq with j4|⟨j4,f5⟩
        ·linarith only[t0,t2,w1,w4,w0,o8,o5,hk,xmu2,y2,y,q1,q6,q0,q3,q7,j3,g8,j4]
        ·rcases splitGap53 h.q.hp (by decide) (0) with f0|f0
         ·linarith only[t0,vr,f0]
         ·rcases step53 k (2) with f3|f3
          ·linarith only[t5,ie,hk,j3,g0,f0,f3]
          ·linarith only[t0,t5,w1,w0,o8,o5,hk,xmu,y2,y,q6,q3,q7,j3,g8,j4,f5,f0,f3]
      ·linarith only[t0,t5,w1,w4,w0,o8,ut,uv,ue,cm,hk,rv,xmu2,y2,y,q1,q6,q0,q7]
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
   ·rcases extra with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,j1]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3,j9]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases extra with ⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
    ·rcases splitGap53 h.q.hp (by decide) (179) with q1|q1
     ·rcases h.vCases with q0|⟨q0,q4,q8,j6,f2,f4⟩
      ·rcases splitGap53 h.q.hp (by decide) (178) with q3|q3
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3]
       ·rcases h.uCases with j3|⟨j3,f1,f6,g0,y0⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,j5,q0,q3,j3]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q1,f6]
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q1,q4,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,g0x0,wax0,wax1,wax2,j5,q1]
    ·linarith only[wax0,q5]
    ·linarith only[wax0,q5]
   ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1,j5,j9,g3⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q5,q1]
     ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,q6,q8]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases step53 p (1653) with q0|q0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j5,j9,j2,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,av,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,j5,j2,q0]
     ·linarith only[wax0,q1]
    ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
     ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j9,q1,q8]
      ·linarith only[wax0,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q6]
    ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j5,j9,j2]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j5,j9,j2]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1,j5,j9,g3⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q5,q6,q4]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q5,j5,j9,q6]
     ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
      ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q5,j1,j9,q1,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q6]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j1,j5,j9,q6]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j1,j5,j9,q6]
    ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9⟩|⟨q5,j1,j5,j9,g3⟩|⟨q5,j1,j5,j9,g3⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q5,q1]
      ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q5,q6,q4]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q5,j5,j9,q6]
     ·rcases h.vCases with q1|⟨q1,q6,j2,j7,f8,f9⟩
      ·rcases extra with ⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8⟩|⟨q0,q4⟩|⟨q0,q4,q8,j6⟩|⟨q0,q4,q8⟩|⟨q0,q4,q8,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q5,j1,j9,q1,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q6]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j1,j5,j9,q6]
     ·rcases extra with ⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,j7⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j1,j5,j9,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,g0x1,y,y2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
