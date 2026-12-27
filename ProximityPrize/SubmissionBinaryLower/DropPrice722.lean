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
theorem payDrop72x1011a0r1:Rules53 .g 256 ⟨6794611849,6443015013,-25783764946,3761771677,9130112696,-12891883973,-2568561144,0,400256246,120,234397895,40000000200,-4957413028,10,499039076,344945356,214046762⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f4,g0⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q6,f4,g0]
  ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,q3,q6,q1,q8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,ez,ezr,q3,q6,q8]
   ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
    ·linarith only[q1,q0]
    ·linarith only[q8,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,q3,q6,j0,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,hz.hw,q3,q6,j3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q6,q0]
   ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
    ·linarith only[q1,q0]
    ·linarith only[q8,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q6,j0,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q3,q6,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,ezr,erz,q3,q6,j0,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q3,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,q3,q6,j3,j0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
    ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
     ·linarith only[q1,q2]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,g3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,q3,q6,j0,q0,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,hz.hw,q3,q6,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,g3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j1]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,g3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,q3,q6,j0,q0,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q5]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,g3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,q3,q6,j0,q0,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q6,j1]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,g3⟩|j1|j1|j1
       ·linarith only[q1,j1]
       ·linarith only[q8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,q3,q6,j0,q0,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q3,q6,q0,g3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q3,q6,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q3,q6,j0,q0,q4,f3,ve,vr]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q8,q2]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ez,erz,q3,q6,j0,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,hz.hw,q3,q6,j0,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ez,erz,q3,q6,j0,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q2]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ez,erz,q3,q6,j0,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q3,q6,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,q3,q6,j0,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q3,q6,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q3,q6,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q6,j0,q0,q4,f3,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f4⟩|⟨q3,q6,f4⟩|⟨q3,q6⟩
  ·rcases hf with q1|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,q6,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,q3,q6,q1]
  ·rcases hf with q1|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q3,q6,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,q3,q6,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,q3,f4]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q3,f4]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.pole.1;have y4:=h.pay.pos;have y6:=h.q.he.2;have o0:=h.q.hc;have o7:=h.cz;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o9,t0,o7,y4,y0,un,uv,av,hg,ie,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[o0,y6,o9,t0,o7,y4,y0,un,uv,hg,ie,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o9,t0,o7,y4,y0,un,uv,av,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o0,y6,o9,t0,o7,y4,y0,un,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o9,t0,o7,y4,y0,un,uv,av,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o0,y6,o9,t0,o7,y4,y0,un,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases h.vCases with q1|⟨q1,q8,j3,j0,f2,g5⟩
    ·rcases step53 w (0) with q0|q0
     ·linarith only[o0,h.bi,o7,y4,y0,re,ut,uk,ue,hk,g0x0,wax0,wax1,wax2,q1,q0]
     ·rcases step53 i (0) with q2|q2
      ·linarith only[o0,y6,h.q.hv.1,o9,t0,o7,y4,y0,ut,hs,g0x0,wax0,wax1,wax2,q0,q2]
      ·rcases step53 k (-1) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,o9,t0,re,ie,hk,q5]
       ·linarith only[o0,y6,h.bi,o7,y4,y0,re,ut,hk,g0x0,wax0,wax1,wax2,q1,q2,q5]
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[y6,vr,q0]
     ·rcases step53 k (2) with q2|q2
      ·linarith only[h.q.hi,ie,hk,q1,j0,q0,q2]
      ·linarith only[o0,y6,h.q.hi,h.bi,o7,y4,y0,hk,g0x0,wax0,wax1,wax2,q1,g5,q0,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[y6,h.q.hi,o9,t0,o7,y4,y0,un,av,cm,ie,hs,hX,lmu,xmu,g0x0,y,q1]
   ·linarith only[y6,h.q.hi,o9,t0,o7,y4,y0,ut,cm,ie,hs,rv,lmu,xmu,g0x0,y,q1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,q0,q2]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,q1,q4,j2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,q1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (180) with q1|q1
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·rcases step53 r (178) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·rcases step53 w (333) with q5|q5
       ·rcases step53 i (0) with j1|j1
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,wax2,q0,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,wax2,q0,q2,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,wax2,q5]
     ·linarith only[hg,high.eq,wax0,q1,q4,j2]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q4,f3]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q8]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
     ·rcases h.vCases with q2|⟨q2,q9,j5,j7,f8,g1⟩
      ·rcases step53 p (798) with q5|q5
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q8,j0,q5]
       ·rcases step53 a (0) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,j0,q0,q2,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q2,q5,j1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j0,q2,q9,g1]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 i (0) with q5|q5
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j0,q0,q2,q5]
       ·linarith only[h.q.he.2,q8,q0,q5]
      ·linarith only[h.q.he.2,h.bi,q8,q0,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,j3,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,y7,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,q1,q8]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4,q7,j2,f0⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q4]
    ·rcases step53 p (373) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,q1,q4,q7,j2,q2]
     ·rcases h.vCases with q5|⟨q5,j4,j6,j9,g2,f9⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,q1,q7,q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q1,j2,q5,j4,f9]
    ·rcases h.vCases with q2|⟨q2,q9,j5,j7,f8,g1⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q1,q4,j2,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q7,q2,q9]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q4,j2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q4,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,q8,j3⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q8,j3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,g0x1,y]

theorem payDrop72x1011a1r0:Rules53 .g 256 ⟨10000003000,9789476684,-9507014544,2191630497,5527668149,-7719298246,-1528908011,0,248980630,120,140982461,40000000200,-2996666850,10,308292494,205605355,127409001⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f4,g0⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,q3,q6,f4,g0]
  ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,un,ez,ezr,erz,az,hz.hw,q3,q6,q1,q8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q3,q6,q8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j0]
   ·rcases h.zero66 with q0|q0|q0|q0
    ·linarith only[q1,q0]
    ·linarith only[q8,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q8,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q3,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q0,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q6,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q6,q0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q8,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q6,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q6,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,q0,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q3,q6,j3,j0]
   ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q0]
    ·linarith only[q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q8,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q3,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q6,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q6,j0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q2]
   ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
    ·linarith only[q1,q0]
    ·linarith only[q8,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q3,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q6,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q6,j0,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q6,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,ezr,erz,hz.hw,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ezr,erz,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f4⟩|⟨q3,q6,f4⟩|⟨q3,q6⟩
  ·rcases hf with q1|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,q6,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q3,q6,q1]
  ·rcases hf with q1|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,q3,q6,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q3,q6,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,q3,f4]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q3,f4]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.pole.1;have y4:=h.pay.pos;have y6:=h.q.he.2;have o0:=h.q.hc;have o2:=h.q.hi;have o7:=h.cz;have o8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o2,h.q.ha,o8,o7,y4,y0,ut,av,hg,hk,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[o0,y6,o2,h.q.hv.2,o8,o7,y4,y0,ut,hg,hk,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o2,h.q.hv.1,h.q.ha,o8,o7,y4,y0,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o0,y6,o2,h.q.hv.2,o8,o7,y4,y0,ut,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o2,h.q.hv.1,h.q.ha,o8,o7,y4,y0,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o0,y6,o2,h.q.hv.2,o8,o7,y4,y0,ut,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases h.vCases with q1|⟨q1,q8,j3,j0,f2,g5⟩
    ·rcases step53 k (0) with q0|q0
     ·rcases step53 i (0) with q2|q2
      ·linarith only[o0,h.q.hv.1,h.b0,h.so,o7,y4,y0,un,ue,hk,g0x0,wax0,wax1,wax2,q0,q2]
      ·linarith only[o0,y6,h.b0,h.so,o7,y4,re,un,ut,hk,g0x0,wax0,wax1,wax2,q1,q2]
     ·linarith only[o0,y6,o2,o8,o7,y4,y0,re,ut,hk,g0x0,wax0,wax1,wax2,q1,q0]
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[y6,vr,q0]
     ·linarith only[o0,y6,o2,h.b0,h.so,o7,y4,y0,hs,g0x0,wax0,wax1,wax2,q1,g5,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[y6,o2,h.q.ha,h.b0,h.so,o7,y4,y0,ut,av,cm,hs,hX,lmu,xmu,g0x0,y,q1]
   ·linarith only[y6,o2,o8,o7,y4,y0,re,ut,cm,hk,hs,rv,lmu,xmu,g0x0,y,q1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (114) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q0]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,q1,q0]
     ·rcases splitGap53 h.q.hp (by decide) (115) with q2|q2
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q4,j2,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,q0,q4,f3,q2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (179) with q1|q1
    ·rcases step53 i (0) with q0|q0
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1,q0]
     ·rcases step53 r (178) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·rcases step53 k (165) with j1|j1
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q2,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,wax2,q0,q2,j1]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,q1,q5]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q2]
      ·rcases splitGap53 h.q.hp (by decide) (89) with q5|q5
       ·linarith only[h.q.he.2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q2,q5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith only[ay,q9,q5]
       ·rcases step53 r (180) with j1|j1
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,q5,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,q0,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,wax0,wax1,wax2,j5]
     ·rcases step53 r (180) with q2|q2
      ·linarith only[hg,high.eq,wax0,q4,j2,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q0,q4,f3,q2]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q8]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
     ·rcases h.vCases with q2|⟨q2,q9,j5,j7,f8,g1⟩
      ·rcases step53 k (213) with q5|q5
       ·rcases step53 b (0) with j1|j1
        ·rcases step53 i (0) with j8|j8
         ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,q8,q5,j8]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q8,j0,q0,q2,j1,j8]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q8,j0,q0,q2,j1]
       ·rcases step53 p (834) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j3,j0,q2,q5,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q2,q5,j1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j0,q2,q9,g1]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·rcases step53 k (213) with q2|q2
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q8,q0,q2]
      ·rcases step53 p (834) with q5|q5
       ·rcases step53 a (0) with j1|j1
        ·linarith only[h.q.he.2,high.eq,g0x0,wax0,j3,j0,q0,q2,q5,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j0,q0,q2,j1]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q0,q2,q5]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,j3,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,y7,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q1,q8]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4,q7,j2,f0⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q4]
    ·rcases step53 p (373) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,q1,q4,q7,j2,q2]
     ·rcases h.vCases with q5|⟨q5,j4,j6,j9,g2,f9⟩
      ·rcases step53 b (0) with j1|j1
       ·linarith only[h.q.hL,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q1,q7,j2,q2,q5,j1]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,q1,q4,q2,q5,j1]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q1,j2,q5,j4,f9]
    ·rcases h.vCases with q2|⟨q2,q9,j5,j7,f8,g1⟩
     ·rcases step53 r (341) with q5|q5
      ·linarith only[h.q.he.2,h.q.ha,lm,g0x0,q4,q2,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q1,j2,q2,q5]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q7,q2,q9]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q4,j2]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q4,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,q8,j3⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q1,q8,j3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]

theorem payDrop72x1074a1r1:MixRules62 .psi 1024 ⟨10000003000,9789476684,-9507014544,2028592068,5690706578,-7719298246,-1488437131,0,159775226,120,140982461,9820433069,-3059438989,10,302327938,0,42503140⟩ 244599863:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f4,g0⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·rcases mix with ⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q6,g0,j0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q6,g0,j0,f2]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
  ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q6,q1,q8,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,av,ezr,erz,q3,q6,q1,q8,q4,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
    ·rcases mix with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7,f8⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,rb,ez,q3,q6,q8,q0,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.limit,h.pay.pole.1,ut,ue,rb,ez,q3,q6,q8,q0,q9,j5]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7,f8⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q3,q6,q8,q0,q4,f3,ve,vr,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pole.1,rb,q3,q6,q8,q0,q4,f3,ve,vr,q9,j5]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j0,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,h.pay.pole.1,ut,erz,q3,q6,j0,q4,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q8,q2]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q6,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q4,q2,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q4,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q4,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q4,q5]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q6,j0,q4,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q3,q6,q4,q2,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q3,q6,q4,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,q4,q2,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,q3,q6,j0,q4,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q3,q6,j3,j0,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,re,ut,ue,erz,q3,q6,j3,j0,q4,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
     ·linarith only[q1,q2]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q6,q4,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q6,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q4,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q6,j0,q4,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q8,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q6,q4,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q6,j0,q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q6,q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q4,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q6,j0,q4,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q6,q1,q8,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
    ·rcases mix with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7,f8⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,rb,ez,q3,q6,q8,q0,q9]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7,f8⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q3,q6,q8,q0,q4,f3,ve,vr,q9]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q6,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q3,q6,j3,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q6,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q6,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q6,q1,q8,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
    ·rcases mix with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7,f8⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,rb,ez,q3,q6,q8,q0,q9]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases mix with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7,f8⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q3,q6,q8,q0,q4,f3,ve,vr,q9]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q6,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q3,q6,j3,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q6,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases mix with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q6,j0,q4]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q6,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q6,q8,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q6,q1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f4⟩|⟨q3,q6,f4⟩|⟨q3,q6⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·by_cases neg:k-r+w<0
     ·rcases more.2 neg with aa|aa <;> linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,q6,q1,q4,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,h.q.hv.2,h.q.he.1,h.q.hr,h.b0,h.q.hs,h.pay.floor,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,q3,neg,aa]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,q6,q1,q4,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,h.q.hv.2,h.q.he.1,h.q.hr,h.b0,h.q.hs,h.pay.floor,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,q3,neg]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q6,q1,q0,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q3,q6,q1,q4]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q3,q6,q1,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases hf with q1|q1
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases costs53 mix hp with ⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q3,q6,q1,j5]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[q0,q2]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,j6⟩|⟨q5,j4,j6⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,q3,q6,q1,q0,q9,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,j6⟩|⟨q5,j4,j6⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,q3,q6,q1,q2,q9,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,j6⟩|⟨q5,j4,j6⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,q3,q6,q1,q2,q9,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases costs53 mix hp with ⟨q2,q9⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q3,q6,q1,j5]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[q0,q2]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,j6⟩|⟨q5,j4,j6⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q3,q6,q1,q0,q9,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,j6⟩|⟨q5,j4,j6⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q3,q6,q1,q2,q9,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,j6⟩|⟨q5,j4,j6⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q3,q6,q1,q2,q9,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q1|⟨q1,q8⟩|q1
   ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q4]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,q3,f4,q8,q7]
    ·linarith only[q1,q0]
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩
    ·linarith only[q1,q0]
    ·linarith only[q1,q4]
    ·linarith only[q1,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,f4,q1,q4]
  ·rcases costs53 mix hp with ⟨q1,q8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q8]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q3,f4,q8]
  ·rcases costs53 mix hp with ⟨q1,q8⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q8]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q3,q6,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.pole.1;have y4:=h.pay.pos;have y6:=h.q.he.2;have o0:=h.q.hc;have o2:=h.q.hi;have o4:=h.q.ha;have o7:=h.cz;have o9:=h.b0;have t0:=h.so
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
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,hL,wax1,q1,q2,q9]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q0,q9,j7]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q0,q9,j7]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q0,q2,j5]
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,hL,wax0,wax1,q0,q9]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q0,q9,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q0,q9,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q0,q2,j5]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,hL,wax1,q1,q5,j4]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q2,j4,j9]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q2,j4,j9]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,hL,wax1,q1,q5,j4]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q2,j4,j9]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q2,j4,j9]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q2,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q2,q9]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q2,j7]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,wax3,q0,j7]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q0,q2,j5]
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q2,q9]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,wax3,q0,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,wax3,q0,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax3,q0,q2,j5]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q1,q5,j4]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q1,q5,j9]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,wax3,q2,j9]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q1,q5,j4]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q1,q5,j9]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax1,wax3,q2,j9]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax3,q2,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax3,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q2,q9]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q2,j7]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q2,j7]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q0,q2,j5]
     ·rcases nearDiv53 nuq2 with q2|⟨q2,q9⟩
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q5,j4]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q5,j9]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax1,wax3,q1,q2,j9]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax3,q1,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[hg,q9,q5]
       ·linarith only[hg,q9,q5]
       ·linarith only[hg,q9,q5]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax3,q0,q2,j6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q1,q5,j4]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q1,q5,j9]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax1,wax3,q2,j9]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q1,q5,j4]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax1,wax3,q1,q5,j9]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hs,g0x0,wax1,wax3,q1,q0,j9]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hs,g0x0,wax3,q1,q0,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax3,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6,j9⟩|⟨q5,j4,j6⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax3,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q1,q2,q9]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q1,q2,j7]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q1,q2,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,av,ue,hs,rv,lmu2,g0x0,wax2,q1,j5]
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q1,q2,q9]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q1,q2,j7]
      ·linarith only[o0,y6,o2,o4,o9,t0,o7,y4,y0,ut,av,hg,hs,wax0,wax2,q1,q2,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,av,ue,hs,rv,lmu2,g0x0,wax2,q1,j5]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax2,q1,q2,q9]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax2,q1,q2,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax2,q1,q2,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,av,ue,hs,rv,lmu,g0x0,wax2,q0,j5]
     ·rcases eqn2 with ⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax2,q1,q2,q9]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax2,q1,q2,j7]
      ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,un,uv,hg,hs,wax0,wax2,q1,q2,j7]
      ·rcases h.vCases with q5|⟨q5,j4,j6,j9,g2,f9⟩
       ·rcases step53 w (0) with j1|j1
        ·linarith only[o0,o2,h.bi,o7,y4,y0,h.oddLimit,un,ue,yn,hk,g0x0,wax0,wax2,j5,q5,j1]
        ·rcases step53 i (0) with j8|j8
         ·linarith only[o0,y6,h.q.hv.1,o9,t0,o7,y4,y0,ut,hs,g0x0,wax0,wax2,j5,j1,j8]
         ·linarith only[o0,y6,o9,t0,o7,y4,y0,re,ut,hs,g0x0,wax0,wax2,j5,q5,j8]
       ·have vr:=hv q5
        rcases nearDiv53 nuq2 with j1|⟨j1,g3⟩
        ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,hs,g0x0,wax0,wax2,q1,j5,q5,f9,j1]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j8|j8
         ·linarith only[y6,vr,j8]
         ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,hs,g0x0,wax0,wax2,j5,q5,f9,j8]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[y6,o2,o4,o9,t0,o7,y4,y0,ut,av,cm,hs,hL,lmu2,g0x0,y2,y,q1,q0]
    ·linarith only[y6,o2,o4,o9,t0,o7,y4,y0,ut,av,cm,hs,lmu2,lmu,g0x0,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
    ·rcases nu with q2|q2
     ·linarith only[y6,o2,o9,t0,o7,y4,y0,un,uv,av,cm,hs,lmu,g0x0,y2,y,q1,q0,q2]
     ·linarith only[y6,o2,h.bi,o7,y4,y0,ut,cm,ie,hk,hs,lmu2,g0x0,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[y6,o2,o9,t0,o7,y4,y0,un,av,ue,cm,hs,rv,lmu,g0x0,y2,y,q4,q2]
     ·linarith only[y6,o2,o9,t0,o7,y4,y0,ut,ue,cm,hs,rv,g0x0,y2,y,q0,q4,q2]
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
   ·rcases extra with ⟨q1,q8,j3,j0⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q8,j3,j0⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (460) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,q8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,q8,q0]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q8,j3,j0⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3,j0]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q8,j3,j0⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3⟩|⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3⟩|⟨q1,q8,j3,_⟩|⟨q1,q8⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax2,j3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
    ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q8,q7]
     ·linarith only[wax0,q0]
    ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q2]
      ·rcases h.vCases with q5|⟨q5,j4,j6,j9,g2,f9⟩
       ·rcases step53 k (853) with j1|j1
        ·rcases step53 a (0) with j8|j8
         ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j0,q7,q2,q5,j1,j8]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q8,j3,j0,q7,q5,j8]
        ·rcases step53 p (3394) with j8|j8
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j3,j0,q7,q5,j1,j8]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax1,wax2,j3,q7,q5,j1,j8]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j0,q7,q5,j4,f9]
     ·linarith only[wax0,q0]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·rcases extra with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5,_⟩|⟨q2,q9⟩
      ·linarith only[wax0,q2]
      ·linarith only[wax0,q2]
      ·linarith only[wax0,q2]
      ·linarith only[wax0,q2]
      ·linarith only[wax0,q2]
      ·linarith only[wax0,q2]
      ·rcases step53 k (853) with q5|q5
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q8,q0,q5]
       ·rcases step53 p (3394) with j1|j1
        ·rcases step53 a (0) with j8|j8
         ·linarith only[h.q.he.2,high.eq,g0x0,wax0,j3,j0,q0,q5,j1,j8]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j0,q0,j5,q5,j8]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q0,j5,q5,j1]
      ·linarith only[wax0,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j0,q7]
     ·linarith only[wax0,q0]
    ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j0,q7]
     ·linarith only[wax0,q0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
     ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q8,q4]
     ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,j3,j0,q4]
     ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
      ·rcases extra with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5,_⟩|⟨q2,q9⟩
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,y7,j0,q0,q9]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
     ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j0,q4]
     ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q8,j0,q4]
    ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
     ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,q8,q4]
     ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,j3,j0,q4]
     ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
      ·rcases extra with ⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5⟩|⟨q2,q9⟩|⟨q2,q9,j5,j7⟩|⟨q2,q9,j5⟩|⟨q2,q9,j5,_⟩|⟨q2,q9⟩
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax1,ge8,j0,q0,q9]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
     ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q8,j0,q4]
     ·rcases extra with ⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7⟩|⟨q0,q4,q7,_⟩|⟨q0,q4⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q8,j0,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,la,high.eq,g0x0,g0x1,y,y2,q1]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q1,q8]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4,q7,j2,f0⟩
    ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q0,q4]
    ·rcases step53 p (1653) with q2|q2
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,y2,q1,q4,j2,q2]
     ·rcases h.vCases with q5|⟨q5,j4,j6,j9,g2,f9⟩
      ·rcases step53 b (0) with j1|j1
       ·linarith only[h.q.hL,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,y2,q1,q7,j2,q2,q5,j1]
       ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,y2,q1,q2,q5,j1]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,q1,j2,q5,j4,f9]
    ·rcases h.vCases with q2|⟨q2,q9,j5,j7,f8,g1⟩
     ·rcases step53 r (1365) with q5|q5
      ·linarith only[h.q.he.2,h.q.ha,lm,g0x0,q4,q2,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,y2,q1,j2,q2,q5]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q7,q2,q9]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q1,q4,j2]
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q1,q4,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q1|⟨q1,q8,j3⟩|q1
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,la,high.eq,g0x0,g0x1,y,y2,q1]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,q1,q8]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]

theorem payDrop72x1096a1r2 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨40000003000,40000003000,-39999997000,9235263965,23390127647,-32625391211,-6404134844,0,1026778506,120,593820515,889040446,-12742277757,10,1297227350,916755808,533677904⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f4,g0⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q6,f4,g0]
  ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q1,q0]
    ·rcases splitGap53 h.modT (by decide) (1024) with q2|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ur,hmin,erz,az,q3,q6,q4,q2]
     ·rcases step53 p (4064) with q5|q5
      ·rcases splitMultiple53 h.hd (by decide) (128) with j1|j1
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,ezr,erz,az,q3,q6,q4,q2,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,q3,q6,q4,q5,j1]
      ·rcases step53 T (4100) with j1|j1
       ·rcases splitMultiple53 h.hd (by decide) (128) with j8|j8
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ezr,erz,q3,q6,q2,q5,j8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ezr,erz,hz.hw,q3,q6,q4,q2,j1,j8]
       ·rcases step53 p (4065) with j8|j8
        ·rcases splitMultiple53 h.hd (by decide) (128) with f1|f1
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,un,ue,ezr,erz,q3,q6,q5,j1,f1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,q3,q6,q4,j8,f1]
        ·rcases splitGap53 h.modT (by decide) (1025) with f1|f1
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ezr,erz,az,q3,q6,q4,j1,j8,f1]
         ·rcases splitMultiple53 hwke (by decide) (256) with f6|f6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.oddLimit,un,ue,yn,ezr,erz,q3,q6,j8,f1,f6]
          ·rcases splitMultiple53 h4 (by decide) (128) with f7|f7
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ezr,erz,q3,q6,j8,f1,f6,f7]
           ·rcases splitGap53 h.modT (by decide) (1032) with f5|f5
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ur,erz,az,q3,q6,q4,f7,f5]
            ·rcases step53 p (4096) with d10x0|d10x0
             ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,ezr,erz,q3,q6,q4,f5,d11x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,q3,q6,q4,d10x0,d11x0]
             ·rcases step53 T (4132) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.cz,un,ezr,erz,hz.hw,q3,q6,q4,d10x0,d11x0]
              ·rcases step53 p (4097) with d12x0|d12x0
               ·rcases splitMultiple53 h.hd (by decide) (129) with d13x0|d13x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,un,ue,ezr,erz,q3,q6,d10x0,d11x0,d13x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,q3,q6,q4,d12x0,d13x0]
               ·rcases splitGap53 h.modT (by decide) (1033) with d13x0|d13x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ezr,erz,az,q3,q6,q4,d11x0,d12x0,d13x0]
                ·rcases splitMultiple53 hwke (by decide) (258) with d14x0|d14x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.oddLimit,un,ue,yn,ezr,erz,q3,q6,d12x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h4 (by decide) (129) with d15x0|d15x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ezr,erz,q3,q6,d12x0,d13x0,d14x0,d15x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,av,ur,erz,q3,q6,q4,d15x0]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith only[q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,av,ur,hmin,ezr,erz,q3,q6,q1,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,q3,q6,q1,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,q3,q6,q0,j2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,q3,q6,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,h.oddLimit,ut,yn,hmin,ezr,erz,q3,q6,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,ut,hmin,ezr,erz,q3,q6,q0,j2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,q3,q6,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,q3,q6,q2,q5]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,hmin,ezr,erz,q3,q6,j2,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,q3,q6,q2,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,hmin,ezr,erz,q3,q6,j2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,q3,q6,q2,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,hmin,erz,hz.hw,q3,q6,q0,q2,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.oddLimit,re,ut,ue,yn,hmin,erz,q3,q6,q0,q7,j2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,q3,q6,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,q3,q6,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,hmin,erz,q3,q6,q0,j2,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ue,hmin,erz,q3,q6,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,hz.hw,q3,q6,q0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,q3,q6,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,q3,q6,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,hmin,erz,q3,q6,q0,j2,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ue,hmin,erz,q3,q6,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,erz,hz.hw,q3,q6,q0,q2]
  ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,hmin,ez,ezr,erz,q3,q6,q8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,av,hmin,ez,ezr,erz,q3,q6,q1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,rb,hmin,ez,ezr,erz,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,hmin,ez,kz,kwz,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f4⟩|⟨q3,q6,f4⟩|⟨q3,q6⟩
  ·rcases hf with q1|q1
   ·by_cases neg:k-r+w<0
    ·rcases more.2 neg with aa|aa <;> linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,q6,q1,h.q.hK,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hr,h.bi,h.q.hs,h.pay.floor,hw,un,um,ur,ue,ut,gr,re,her,ef,lf,rb,q3,neg,aa]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,q6,q1,h.q.hK,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hr,h.bi,h.q.hs,h.pay.floor,hw,un,um,ur,ue,ut,gr,re,her,ef,lf,rb,q3,neg]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,q3,q6,q1]
  ·rcases hf with q1|q1
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,q3,q6,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,q3,q6,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hmin,gr,her,q3,f4]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,gr,her,hw,q3,f4]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,gr,her,hw,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.pole.1;have y4:=h.pay.pos;have y6:=h.q.he.2;have y8:=h.q.hv.1;have o0:=h.q.hc;have o2:=h.q.hi;have o7:=h.cz;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o2,y8,h.q.ha,o9,t0,o7,y4,y0,av,hmin,hg,hs,hX,lmu,wax0,wax1,q1]
    ·linarith only[o0,y6,o2,h.q.hv.2,o9,t0,o7,y4,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o2,y8,h.q.ha,o9,t0,o7,y4,y0,av,hmin,hg,hs,xmu,wax0,wax1,wax3,q1]
    ·linarith only[o0,y6,o2,o9,t0,o7,y4,ut,uv,hmin,hg,ie,hs,xmu,wax0,wax1,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[o0,y6,o2,y8,h.q.ha,o9,t0,o7,y4,y0,av,hmin,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o0,y6,o2,h.q.hv.2,o9,t0,o7,y4,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax3,q1]
   ·rcases h.vCases with q1|⟨q1,q8,j3,j0,f2,g5⟩
    ·rcases step53 w (0) with q0|q0
     ·linarith only[o0,o2,o7,y4,y0,un,uk,ue,hmin,hk,g0x0,wax0,wax1,wax2,q1,q0]
     ·rcases h.uCases with q2|⟨q2,q9,j5,j7,f8⟩
      ·rcases step53 i (0) with q5|q5
       ·linarith only[o0,y6,y8,o9,t0,o7,y4,y0,hmin,hs,g0x0,wax0,wax1,wax2,q0,q2,q5]
       ·linarith only[o0,y6,o9,t0,o7,y4,y0,re,hmin,hs,g0x0,wax0,wax1,wax2,q1,q2,q5]
      ·linarith only[o0,y6,o2,o7,y4,uk,ur,hmin,hk,g0x0,wax0,wax1,wax2,q1,q2,q9]
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[y6,vr,q0]
     ·linarith only[o0,y6,o2,o9,t0,o7,y4,y0,hmin,hs,g0x0,wax0,wax1,wax2,q1,g5,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[y6,o2,y8,h.q.ha,o9,t0,o7,y4,y0,av,cm,hmin,hk,hX,lmu,xmu,g0x0,y,q1]
   ·linarith only[y6,o2,o9,t0,o7,y4,ut,uv,ue,cm,hmin,hk,rv,lmu,xmu,g0x0,y,q1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q1|⟨q1,q8,j3,j0,f2⟩
    ·rcases splitMultiple53 hgre (by decide) (-716) with q0|q0
     ·rcases splitMultiple53 hkpe (by decide) (282) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,q1,q0,q2]
      ·rcases splitMultiple53 htri (by decide) (718) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2,q5]
       ·rcases splitMultiple53 h.hd (by decide) (128) with j1|j1
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,g0x0,wax0,wax1,q5,j1]
        ·rcases splitMultiple53 hgap (by decide) (103) with j8|j8
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,high.eq,wax0,wax1,j1,j8]
         ·rcases splitMultiple53 hkpe (by decide) (285) with f1|f1
          ·rcases step53 i (0) with f6|f6
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,j8,f1,f6]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,yn,ya,hg,la,high.eq,wax0,wax1,q1,j1,f6]
          ·rcases splitMultiple53 htri (by decide) (726) with f6|f6
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,f1,f6]
           ·rcases splitGap53 h.q.hp (by decide) (934) with f7|f7
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,wax0,wax1,q1,j8,f6,f7]
            ·rcases splitMultiple53 hkpe (by decide) (286) with f5|f5
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q1,f6,f7,f5]
             ·rcases splitMultiple53 hgap (by decide) (104) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q1,f5,d10x0]
              ·rcases splitMultiple53 hwke (by decide) (1725) with d11x0|d11x0
               ·rcases splitMultiple53 htri (by decide) (731) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q1,d10x0,d12x0]
                ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d10x0,d11x0,d12x0]
               ·rcases splitMultiple53 hkpe (by decide) (288) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q1,d11x0,d12x0]
                ·rcases splitGap53 h.q.hp (by decide) (943) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q1,d12x0,d13x0]
                 ·rcases splitMultiple53 h4 (by decide) (393) with d14x0|d14x0
                  ·linarith only[high.eq,g0x0,wax0,d10x0,d13x0,d14x0]
                  ·rcases splitMultiple53 hgap (by decide) (105) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q1,d14x0,d15x0]
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q1,d15x0]
     ·rcases step53 i (0) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hmin,hg,la,high.eq,wax0,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,high.eq,wax0,wax1,q1,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hmin,hg,high.eq,wax0,wax1,q8,j3]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with q1|⟨q1,q8,j3,j0,f2⟩
    ·rcases splitMultiple53 hkpe (by decide) (333) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,high.eq,wax0,wax1,wax2,q1,q0]
     ·rcases splitMultiple53 htri (by decide) (102) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q1,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,q1,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hmin,hg,high.eq,wax0,wax1,wax2,q8,j3]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases h.vCases with q2|⟨q2,q9,j5,j7,f8,g1⟩
      ·rcases step53 r (1365) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (686) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,av,hmin,hg,lm,high.w2,wax0,wax1,wax2,q4,q5,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,hmin,lm,high.w2,g0x0,wax0,wax1,wax2,q5,j1]
       ·rcases splitMultiple53 hkpe (by decide) (427) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4,q2,q5,j1]
        ·rcases splitMultiple53 hgap (by decide) (342) with j8|j8
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,j1,j8]
         ·rcases splitGap53 h.modT (by decide) (686) with f1|f1
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,j8,f1]
          ·rcases splitMultiple53 hwke (by decide) (2227) with f6|f6
           ·rcases splitMultiple53 htri (by decide) (-1) with f7|f7
            ·rcases splitMultiple53 hwke (by decide) (2224) with f5|f5
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,j8,f5]
             ·rcases splitMultiple53 hkpe (by decide) (428) with d10x0|d10x0
              ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,j8,f5,d10x0]
              ·linarith only[h.q.he.2,hg,high.eq,wax0,f6,f7,d10x0]
            ·rcases h.uCases with f5|⟨f5,g7,g6,g8,g9⟩
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,f1,f6,f7,f5]
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.w5,g0x0,wax0,j8,f6,g6]
           ·rcases splitMultiple53 h4 (by decide) (771) with f7|f7
            ·linarith only[high.eq,g0x0,wax0,j8,f6,f7]
            ·rcases splitMultiple53 hkpe (by decide) (429) with f5|f5
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4,f7,f5]
             ·rcases splitGap53 h.modT (by decide) (688) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,f5,d10x0]
              ·rcases splitMultiple53 h4 (by decide) (773) with d11x0|d11x0
               ·rcases h.uCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4⟩
                ·rcases splitMultiple53 htri (by decide) (-1) with d13x0|d13x0
                 ·linarith only[h.q.he.2,hg,high.eq,wax0,f5,d11x0,d13x0]
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d10x0,d11x0,d12x0,d13x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d10x0,d11x0,d12x2]
               ·rcases splitMultiple53 hrp (by decide) (-345) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (431) with d13x0|d13x0
                 ·rcases step53 i (0) with d14x0|d14x0
                  ·linarith only[h.q.he.1,h.q.ha,lm,high.eq,g0x0,wax0,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 hwke (by decide) (2237) with d15x0|d15x0
                   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d12x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·linarith only[g0x0,wax0,d12x0,d15x0,d16x0]
                    ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.w5,g0x0,wax0,d13x0,d16x0]
                 ·rcases splitMultiple53 hgap (by decide) (345) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d13x0,d14x0]
                  ·rcases splitMultiple53 hkpe (by decide) (432) with d15x0|d15x0
                   ·rcases splitGap53 h.modT (by decide) (694) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d14x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d15x0,d16x0]
                   ·rcases splitMultiple53 hgap (by decide) (346) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d15x0,d16x0]
                    ·rcases splitGap53 h.modT (by decide) (694) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d16x0,d17x0]
                     ·rcases splitMultiple53 hwke (by decide) (2253) with d18x0|d18x0
                      ·rcases splitMultiple53 htri (by decide) (-1) with d19x0|d19x0
                       ·rcases splitMultiple53 hwke (by decide) (2250) with d20x0|d20x0
                        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d16x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (433) with d21x0|d21x0
                         ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d16x0,d20x0,d21x0]
                         ·linarith only[h.q.he.2,hg,high.eq,wax0,d18x0,d19x0,d21x0]
                       ·rcases h.uCases with d20x0|⟨d20x0,d20x1,d20x2,d20x3,d20x4⟩
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d17x0,d18x0,d19x0,d20x0]
                        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.w5,g0x0,wax0,d16x0,d18x0,d20x2]
                      ·rcases splitMultiple53 h4 (by decide) (780) with d19x0|d19x0
                       ·linarith only[high.eq,g0x0,wax0,d16x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (434) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4,d19x0,d20x0]
                        ·rcases splitGap53 h.modT (by decide) (696) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d20x0,d21x0]
                         ·rcases splitMultiple53 h4 (by decide) (782) with d22x0|d22x0
                          ·rcases h.uCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4⟩
                           ·rcases splitMultiple53 hgre (by decide) (1) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d21x0,d22x0,d23x0,d24x0]
                            ·linarith only[h.q.he.2,hg,high.eq,wax0,d20x0,d22x0,d24x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d21x0,d22x0,d23x2]
                          ·rcases splitMultiple53 hrp (by decide) (-349) with d23x0|d23x0
                           ·rcases splitMultiple53 hkpe (by decide) (436) with d24x0|d24x0
                            ·rcases step53 i (0) with d25x0|d25x0
                             ·linarith only[h.q.he.1,h.q.ha,lm,high.eq,g0x0,wax0,d23x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hwke (by decide) (2263) with d26x0|d26x0
                              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d23x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (130) with d27x0|d27x0
                               ·linarith only[g0x0,wax0,d23x0,d26x0,d27x0]
                               ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.w5,g0x0,wax0,d24x0,d25x0,d27x0]
                            ·rcases splitMultiple53 hrp (by decide) (-350) with d25x0|d25x0
                             ·rcases splitMultiple53 hkpe (by decide) (437) with d26x0|d26x0
                              ·rcases splitGap53 h.modT (by decide) (702) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,av,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4,d25x0,d26x0,d27x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,high.eq,high.w2,g0x0,wax0,wax1,wax2,d25x0,d26x0,d27x0]
                              ·rcases splitMultiple53 hgap (by decide) (350) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d26x0,d27x0]
                               ·rcases splitMultiple53 hwke (by decide) (2278) with d28x0|d28x0
                                ·rcases splitMultiple53 htri (by decide) (-1) with d29x0|d29x0
                                 ·rcases splitMultiple53 hwke (by decide) (2276) with d30x0|d30x0
                                  ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d27x0,d30x0]
                                  ·rcases splitMultiple53 hkpe (by decide) (438) with d31x0|d31x0
                                   ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d27x0,d30x0,d31x0]
                                   ·linarith only[h.q.he.2,hg,high.eq,wax0,d28x0,d29x0,d31x0]
                                 ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d27x0,d28x0,d29x0]
                                ·rcases splitMultiple53 htri (by decide) (-1) with d29x0|d29x0
                                 ·rcases splitMultiple53 hgap (by decide) (351) with d30x0|d30x0
                                  ·linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,high.eq,wax0,d28x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 hkpe (by decide) (439) with d31x0|d31x0
                                   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d30x0,d31x0]
                                   ·rcases splitMultiple53 hrp (by decide) (-353) with d32x0|d32x0
                                    ·rcases splitMultiple53 hwke (by decide) (2289) with d33x0|d33x0
                                     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (132) with d34x0|d34x0
                                      ·linarith only[g0x0,wax0,d32x0,d33x0,d34x0]
                                      ·rcases splitMultiple53 hgap (by decide) (355) with d35x0|d35x0
                                       ·linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,high.eq,d29x0,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d29x0,d35x0]
                                    ·linarith only[h.q.he.2,hg,high.eq,wax0,d29x0,d31x0,d32x0]
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d28x0,d29x0]
                             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d24x0,d25x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d22x0,d23x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q2,d11x0,d12x0]
      ·linarith only[q1,f8]
    ·rcases step53 p (6773) with q0|q0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j3,j0,q0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q2|q2
      ·rcases h.vCases with q5|⟨q5,j4,j6,j9,g2,f9⟩
       ·rcases splitMultiple53 hgre (by decide) (1) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j3,j0,q5,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q1,j3,q0,q2,q5,j1]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,j0,q5,j4,f9]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,j3,j0,q2]
    ·rcases h.vCases with q0|⟨q0,q4,q7,j2,f0,f3⟩
     ·rcases step53 r (1365) with q2|q2
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,q8,q0,q2]
      ·rcases splitMultiple53 hkpe (by decide) (427) with q5|q5
       ·linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,q8,q2,q5]
       ·rcases splitMultiple53 hgap (by decide) (342) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j0,q0,q5,j1]
        ·rcases splitMultiple53 hwke (by decide) (2226) with j8|j8
         ·rcases splitMultiple53 htri (by decide) (-1) with f1|f1
          ·linarith only[h.q.he.2,h.q.ha,lm,q8,q0,f1]
          ·linarith only[h.q.he.2,high.eq,g0x0,wax0,j1,j8,f1]
         ·rcases splitMultiple53 hgre (by decide) (1) with f1|f1
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j0,q0,j8,f1]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q8,f1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0⟩|⟨q1,q8,j3,j0,f2⟩|⟨q1,q8,j3,j0,f2⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·linarith only[q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,q1,j3,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,uv,hmin,high.eq,high.w2,high.w5,g0x0,wax0,y7,q1,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,q1,q8,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,q1,q8,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,q1,q8]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2⟩|⟨q0,q4,q7,j2,f0⟩|⟨q0,q4,q7,j2,f0⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith only[q0,q2]
     ·rcases h.vCases with q5|⟨q5,j4,j6,j9,g2,f9⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.floor,av,hmin,lm,high.eq,g0x0,g0x1,y,q1,q9,q5]
      ·linarith only[q0,g2]
    ·rcases splitMultiple53 hkpe (by decide) (725) with q2|q2
     ·linarith only[h.q.he.1,h.q.ha,hmin,high.eq,g0x0,q1,q4,q2]
     ·rcases splitMultiple53 hgap (by decide) (683) with q5|q5
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,q2,q5]
      ·rcases splitMultiple53 hkpe (by decide) (726) with j1|j1
       ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q1,q4,q5,j1]
       ·rcases splitMultiple53 hrp (by decide) (-685) with j8|j8
        ·rcases splitMultiple53 hkpe (by decide) (727) with f1|f1
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q1,q4,j8,f1]
         ·rcases splitMultiple53 hgap (by decide) (685) with f6|f6
          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,j8,f1,f6]
          ·rcases splitMultiple53 hkpe (by decide) (728) with f7|f7
           ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q1,q4,f6,f7]
           ·rcases splitMultiple53 hgap (by decide) (686) with f5|f5
            ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,f7,f5]
            ·rcases splitMultiple53 hkpe (by decide) (729) with d10x0|d10x0
             ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q1,q4,f5,d10x0]
             ·rcases splitMultiple53 hrp (by decide) (-688) with d11x0|d11x0
              ·rcases splitMultiple53 hkpe (by decide) (730) with d12x0|d12x0
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q1,q4,d11x0,d12x0]
               ·rcases splitMultiple53 hgap (by decide) (688) with d13x0|d13x0
                ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,d11x0,d12x0,d13x0]
                ·rcases splitMultiple53 hkpe (by decide) (731) with d14x0|d14x0
                 ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q1,q4,d13x0,d14x0]
                 ·rcases splitGap53 h.q.hp (by decide) (1376) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q0,j2,d13x0,d14x0,d15x0]
                  ·rcases splitMultiple53 hgap (by decide) (689) with d16x0|d16x0
                   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,d15x0,d16x0]
                   ·rcases splitMultiple53 hwke (by decide) (4221) with d17x0|d17x0
                    ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q1,q4,d16x0,d17x0]
                    ·rcases step53 G (4136) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q0,q7,j2,d16x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hwke (by decide) (4222) with d19x0|d19x0
                      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q1,d18x0,d19x0]
                      ·rcases splitGap53 h.q.hp (by decide) (1378) with d20x0|d20x0
                       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d18x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (690) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,d20x0,d21x0]
                        ·rcases splitMultiple53 hwke (by decide) (4227) with d22x0|d22x0
                         ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q1,q4,d21x0,d22x0]
                         ·rcases step53 k (2933) with d23x0|d23x0
                          ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q1,q4,d22x0,d23x0]
                          ·rcases splitGap53 h.q.hp (by decide) (1380) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,lm,high.w2,g0x0,g0x1,y,q0,j2,d21x0,d23x0,d24x0]
                           ·rcases splitMultiple53 hgap (by decide) (691) with d25x0|d25x0
                            ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,d24x0,d25x0]
                            ·rcases step53 k (2937) with d26x0|d26x0
                             ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q1,q4,d25x0,d26x0]
                             ·rcases splitMultiple53 hwke (by decide) (4234) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q0,q7,j2,d25x0,d26x0,d27x0]
                              ·rcases splitGap53 h.q.hp (by decide) (1382) with d28x0|d28x0
                               ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,ut,lm,high.w2,g0x0,g0x1,y,q0,j2,d27x0,d28x0]
                               ·rcases splitMultiple53 hgap (by decide) (692) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,d28x0,d29x0]
                                ·rcases step53 p (3408) with d30x0|d30x0
                                 ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,q1,q4,j2,d29x0,d30x0]
                                 ·rcases splitMultiple53 hwke (by decide) (4240) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,g0x1,y,q1,q7,j2,d30x0,d31x0]
                                  ·rcases splitGap53 h.q.hp (by decide) (1384) with d32x0|d32x0
                                   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,ut,lm,high.w2,g0x0,g0x1,y,q0,j2,d31x0,d32x0]
                                   ·rcases splitMultiple53 hgap (by decide) (693) with d33x0|d33x0
                                    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,d32x0,d33x0]
                                    ·rcases step53 p (3413) with d34x0|d34x0
                                     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,q1,q4,j2,d33x0,d34x0]
                                     ·rcases splitMultiple53 hwke (by decide) (4246) with d35x0|d35x0
                                      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,d33x0,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,d35x0]
              ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,d10x0,d11x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,av,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q7,j2,j1,j8]
    ·rcases h.vCases with q2|⟨q2,q9,j5,j7,f8,g1⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with q5|q5
      ·rcases step53 k (2901) with j1|j1
       ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,q1,q4,q2,j1]
       ·rcases splitMultiple53 hwke (by decide) (4181) with j8|j8
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,q0,j2,q2,q5,j1,j8]
        ·rcases splitMultiple53 h.hd (by decide) (128) with f1|f1
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,g0x1,y,q0,j2,q2,j1,j8,f1]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,j2,q2,q5,f1]
      ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q4,q5]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q7,q2,q9]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,q1,q0,q4,j2]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,q1,q0,q4,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,q8,j3⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,la,high.eq,g0x0,y,q1]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,lm,la,high.eq,g0x0,y,q1,q8,j3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,lm,high.eq,high.w2,g0x0,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
