import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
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
theorem pay71PX143plainx0q3:Rules53 .p 128 ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q2,j3,f8⟩|⟨q3,q2,j3,f8,g4⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ue,ezr,erz,q3,q2,j3,f8]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,re,ue,ezr,erz,q3,q2,j3,f8,g4]
  ·rcases h.fix with q0|⟨q0,q9,j1⟩
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,rb,ez,q3,q2,q0,q7]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith only[q0,q6]
     ·linarith only[q7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j7,q8,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q0,j7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q6]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith only[q0,q6]
     ·linarith only[q7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q2,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q2,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j7,q8]
    ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
     ·rcases h.noGPay with q4|⟨q4,j5⟩|q4
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q4]
      ·linarith only[q0,q4]
      ·rcases h.zero67 with q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q7,q5]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[q7,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,q8,q6,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q0,q8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j0]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[q7,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,q6,q5,j8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q6,j0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q2,q0,q8,q6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q2,q0,q8,q6,q5]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[q7,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,q8,q6,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q6,j0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q2,q0,q8,q6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q2,q0,q6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q2,q0,q6,j0]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[q7,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,q8,q6,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q6,j0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q0,q8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q2,q0,q6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q2,q0,q6,j0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,q3,q2,q8,q6,j2,f4,ve,vr]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith only[q0,q6]
     ·linarith only[q7,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q2,q0,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,q8,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q3,q2,q8,j2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q4,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q2,q0,q8,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q2,q0,q8,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q3,q2,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q2,q0,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q2,q0,q8,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q3,q2,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q0,q8,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q4]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q2,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,rb,ez,ezr,erz,q3,q2,j3]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,hz.hw,q3,q2,q7]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,av,ez,ezr,erz,az,q3,q2,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q2,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,j7,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q3,q2,q0,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,q3,q2,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,q3,q2,j3]
  ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q3,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,uk,ez,kz,q2,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,q2,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,q2,j3,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,j3,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,q3,q2,j3,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·rcases h.bucket hg with q6|⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2⟩
     ·rcases h.uCases with q4|⟨q4,j5,f9,g1,y0⟩
      ·rcases step53 k (64) with q5|q5
       ·rcases step53 b (0) with j0|j0
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ef,her,q3,q2,j3,q1,q6,q4,q5,j0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,hw,q3,q2,j3,q1,q6,q4,j0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,q3,q2,j3,q1,q6,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (64) with q5|q5
       ·linarith only[h.q.he.2,hg,hw,q0,f9,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,ef,q3,q2,j3,q1,q6,j5,q5]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
    ·rcases step53 r (129) with q6|q6
     ·linarith only[hg,q3,q0,q7,q8,q6]
     ·rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (64) with q5|q5
       ·linarith only[h.q.he.2,q6,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q1,f5,q4,q5]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have t3:=h.cz;have t4:=h.bi;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o3,o5,t4,t6,t3,o1,um,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o5,t4,t6,t3,o1,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o5,t4,t6,t3,o1,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j1,j4,f3,g5⟩
    ·rcases step53 k (0) with q1|q1
     ·rcases h.uCases with q6|⟨q6,j2,f1,j9,f7⟩
      ·rcases step53 b (0) with q4|q4
       ·rcases step53 i (0) with q5|q5
        ·linarith only[o6,o4,t6,t3,o1,y8,un,ue,hk,g0x0,wax0,wax1,wax2,q1,q4,q5]
        ·linarith only[o6,o3,t6,t3,o1,y8,re,hs,g0x0,wax0,wax1,wax2,q0,q6,q4,q5]
       ·linarith only[o6,o3,t4,t6,t3,o1,y8,re,hk,g0x0,wax0,wax1,wax2,q0,q6,q4]
      ·rcases h.cash67 with q4|⟨q4,j5⟩
       ·linarith only[j2,q4]
       ·linarith only[o6,o3,o5,t4,t3,o1,uk,hk,g0x0,wax0,wax1,wax2,q0,q6,f1,j9,j5]
     ·linarith only[o6,o3,h.q.hi,t4,t3,o1,y8,ue,hk,g0x0,wax0,wax1,wax2,q0,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[o3,vr,q1]
     ·linarith only[o6,o3,h.q.hi,t4,t6,t3,o1,y8,hs,g0x0,wax0,wax1,wax2,q0,g5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o3,o4,h.q.ha,t4,t6,t3,o1,y8,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,q0]
   ·linarith only[o3,t4,t6,t3,o1,ut,uv,ue,cm,ie,hk,rv,lmu,xmu,g0x0,y,q0]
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
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases step53 r (127) with q1|q1
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
      ·linarith only[h.q.he.2,q1,q6]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,q6]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases step53 r (102) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (50) with q6|q6
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q6]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q6]
     ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,wax3,q0,q1,q6]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,q0,q6,j2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,q9,j1]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,la,high.eq,wax0,wax1,wax2,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q9,j1]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
       ·rcases splitGap53 h.modT (by decide) (110) with q4|q4
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,q7,q6,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,q4]
       ·linarith only[q0,f7]
     ·rcases step53 p (1013) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,q0,q9,j4,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,q0,j1,q1]
     ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4,q1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q9]
   ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8,g0⟩|⟨q1,q7,j7,q8,g0⟩
    ·rcases h.cash67 with q6|⟨q6,j2⟩
     ·linarith only[q1,q6]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0,j2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q0,q1,j7,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,q0,q1,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q1,q7,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q1,q7,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j1⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·rcases h.uCases with q6|⟨q6,j2,f1,j9,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q4|q4
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q4]
      ·rcases h.highCash64 high with ⟨q5,j8⟩|q5|⟨q5,j8,g7,g8⟩|⟨q5,j8,g7,g8⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
        ·linarith only[q6,q5,j0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j6|j6
         ·rcases step53 r (256) with f0|f0
          ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j0,f0]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j0,j6,f0]
         ·rcases step53 k (256) with f0|f0
          ·rcases step53 b (0) with f6|f6
           ·linarith only[h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ya,lm,g0x0,g0x1,y,q0,q9,j1,q6,j0,j6,f0,f6]
           ·linarith only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,q0,q9,j1,q1,q6,q4,j0,f6]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ya,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j0,j6,f0]
       ·rcases h.mains60 high with ⟨j0,f2⟩|⟨j0,f2,g3,g6⟩|⟨j0,f2,g3,g6⟩|⟨j0,f2,g3,g6,g9⟩|⟨j0,f2,g3,g6,g9⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j6|j6
         ·linarith only[q6,j0,j6]
         ·rcases step53 r (256) with f0|f0
          ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j6,f0]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,q5,j6,f0]
        ·rcases step53 r (256) with j6|j6
         ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j6]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,q5,j6]
        ·rcases step53 k (256) with j6|j6
         ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,q0,q4,q5,f2,j6]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,q0,q9,j1,q1,q6,q4,j6]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,q5,f2]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,q5,f2]
       ·linarith only[h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j8,g7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·linarith only[ay,j8,j0]
        ·rcases step53 k (256) with j6|j6
         ·rcases step53 b (0) with f0|f0
          ·rcases step53 i (0) with f6|f6
           ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,q0,j8,j6,f6]
           ·linarith only[h.q.he.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,q0,q9,j1,q1,q6,q4,f0,f6]
          ·linarith only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,q0,q9,j1,q1,q6,q4,f0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j8,j6]
     ·rcases splitGap53 h.q.hp (by decide) (128) with q4|q4
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,f1,q4]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,g0x0,g0x1,y,q0,q9,j1,q1,j2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (128) with q6|q6
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,q1,q7,q6]
     ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q7,f5,q6]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
theorem pay71PX213plainx0q3:Rules53 .p 64 ⟨802483345,455048475,-115135576,119442856,427444500,-546871355,-119851577,0,30497403,390648797,15379746,27688643,-207864084,470732,13176759,3171287,24274865⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q2,j3,f8⟩|⟨q3,q2,j3,f8,g4⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ue,ezr,erz,q3,q2,j3,f8]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,re,ue,ezr,erz,q3,q2,j3,f8,g4]
  ·rcases h.fix with q0|⟨q0,q9,j1⟩
   ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,az,q3,q2,q0,q1]
    ·linarith only[q0,q1]
    ·rcases h.zeros60 with ⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2,f1,j9⟩|⟨q6,j2,f1,j9⟩|⟨q6,j2,f1,j9⟩|⟨q6,j2,f1,j9⟩|⟨q6,j2,f1,j9⟩
     ·linarith only[q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,q3,q2,q0,q1,j2]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[j2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q0,j9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.floor,ut,ez,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q0,f1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[j2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q3,q2,q0,j9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q2,q0,j9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,f1,j9]
     ·rcases h.neg hz with q4|⟨q4,j5⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[j2,q5]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,j9,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,j9,j8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,q5]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,j9,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,j9,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,j0]
      ·rcases h.zero67 with q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q2,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q2,q4,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,ue,ezr,q3,q2,q0,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ue,ezr,q3,q2,q0,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q2,q4,q5]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q0,q4]
      ·linarith only[j2,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,j9,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q2,q0,j9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q2,q0,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q3,q2,q0,j9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q2,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q2,q0,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,j9,j5,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q2,q0,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,j9,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q2,q0,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q0,j9,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q3,q2,q0,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,j9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q0,q5]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q2,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,rb,ez,ezr,erz,q3,q2,j3]
  ·rcases h.fix with q0|⟨q0,q9,j1⟩
   ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q1]
    ·linarith only[q0,q1]
    ·rcases h.zeros60 with ⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2,f1,j9⟩|⟨q6,j2,f1,j9⟩|⟨q6,j2,f1,j9⟩|⟨q6,j2,f1,j9⟩|⟨q6,j2,f1,j9⟩
     ·linarith only[q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,q3,q2,q0,q1,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q3,q2,q0,q1,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q0,f1,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,ezr,q3,q2,q1,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,ezr,q3,q2,q1,j9]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q2,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,uk,ez,kwz,q3,q2,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,um,ut,uk,ez,kwz,q3,q2,j3]
  ·rcases h.fix with q0|⟨q0,q9,j1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,q3,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q6|q6
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kwz,q2,q0,q6]
     ·rcases h.zeros60 with ⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5,f9,g1⟩|⟨q4,j5,f9,g1⟩|⟨q4,j5,f9,g1⟩|⟨q4,j5,f9,g1⟩|⟨q4,j5,f9,g1⟩
      ·linarith only[q0,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·rcases step53 w (0) with j0|j0
        ·rcases h.vCases with j6|⟨j6,y1,y3,y4,y5,y2⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,q2,q0,q1,q6,j0,j6]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j6
          linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q3,q2,q1,j6,y2,ve]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,ay,ez,q2,q0,q1,j5,q5,j0]
       ·rcases step53 w (0) with j0|j0
        ·rcases h.vCases with j6|⟨j6,y1,y3,y4,y5,y2⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,q2,q0,q1,q6,j0,j6]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j6
          linarith only[ya,q5,y1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,q3,q2,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.floor,ut,ez,q3,q2,q0,j5,f9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,q3,q2,q0,j5,f9,g1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.floor,ut,ez,q3,q2,q0,j5,f9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,q3,q2,q0,j5,f9,g1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,q3,q2,q0,j5,f9,g1]
   ·rcases h.uCases with q1|⟨q1,q7,j7,q8,g0⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
     ·linarith only[h.q.hv.1,ez,kwz,q3,q6]
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·linarith only[q0,q1,q4]
      ·rcases splitMultiple53 hb0 (by decide) (-3) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.bi,h.cz,h.pay.pos,ez,kwz,q2,q9,q1,q4,q5]
       ·rcases step53 w (0) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,kwz,q2,q9,q1,q6,q4,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ez,q3,q2,q1,q4,j0]
    ·rcases h.cash67 with q6|⟨q6,j2⟩
     ·linarith only[q0,q6]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
      ·linarith only[h.q.hv.1,ez,kwz,q3,q4]
      ·rcases step53 T (10) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,q3,q2,q9,q1,j7,j2,q5]
       ·rcases splitGap53 h.modT (by decide) (2) with j0|j0
        ·linarith only[um,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,q3,q2,q9,q4,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uk,cm,hg,q2,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,gr,her,q2,j3]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,gr,her,q3,q2,j3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,gr,her,hw,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o6:=h.q.hc;have o8:=h.q.hi;have t3:=h.cz;have t4:=h.bi;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o3,o4,h.q.hv.2,t4,t6,t3,o1,um,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o4,h.q.hv.2,t4,t6,t3,o1,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o4,h.q.hv.2,t4,t6,t3,o1,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[o6,o8,o4,h.q.hr,t4,t6,t3,o1,y8,re,ur,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o3,o8,o4,h.q.ha,t4,t6,t3,o1,y8,av,cm,hs,hL,hX,lmu,g0x0,y,q0]
   ·linarith only[o4,t4,t6,t3,o1,re,ut,ur,ue,cm,hk,hs,lmu,xmu,g0x0,y,q0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q9,j1]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q7]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q0,q9,j4,q1]
     ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,q0,q9,j4,q1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q0,q9,j1,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax1,ge8,q0,q9,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q9,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q9,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q9]
   ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8,g0⟩|⟨q1,q7,j7,q8,g0⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0,q7]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q0,q1,q7,j7,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,g0x1,y,q0,q1,q7,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q1,q7,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q1,q7,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j1⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y,q0,q9,j1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost702x151q3:Rules53 .p 1024 ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q2,j3,f8⟩|⟨q3,q2,j3,f8,g4⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,q3,q2,j3,f8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ezr,erz,q3,q2,j3,f8,g4]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,re,av,ezr,erz,hz.hw,q3,q2,q7]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·rcases h.cash67 with q6|⟨q6,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,re,av,ezr,erz,hz.hw,q3,q2,q0,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q2,q0,q7]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,j7,q8,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q2,q1,j7,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,q6]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,j7,q8]
    ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q1,q8,q6,j5,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q1,q8,q6,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q1,q8,q6,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,q4]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q2,q1,q8,q6,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,q8,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q2,q1,q8,j2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ezr,erz,q3,q2,q8,q6,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q2,q1,q8,q6,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,q8,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.floor,re,av,rb,ez,ezr,erz,hz.hw,q3,q2,j3]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,av,ez,ezr,erz,hz.hw,q3,q2,q7]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,av,ez,ezr,erz,az,hz.hw,q3,q2,q0,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q2,q0,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q2,q1,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,j7,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q3,q2,q0,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2,j3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2,j3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,ie,q2,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,q2,j3]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q2,j3,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·rcases h.bucket hg with q6|⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2⟩
     ·rcases h.uCases with q4|⟨q4,j5,f9,g1,y0⟩
      ·rcases step53 k (512) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ef,her,q3,q2,j3,q6,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,q3,q2,j3,q1,q6,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (512) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,hw,q0,f9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,q3,q2,j3,q1,q6,j5,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
    ·rcases step53 r (1025) with q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,q3,q0,q7,q8,q6]
     ·rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (512) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q6,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q1,f5,q4,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o8:=h.q.hi;have t3:=h.cz;have t4:=h.bi;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j1,j4,f3,g5⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,uk,ue,hk,g0x0,wax0,wax1,wax2,q0,q1]
     ·rcases h.uCases with q6|⟨q6,j2,f1,j9,f7⟩
      ·rcases step53 i (0) with q4|q4
       ·rcases step53 k (0) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,q1,q4,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,q0,q1,q6,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,g0x0,wax0,wax1,wax2,q0,q6,q4]
      ·rcases h.cash67 with q4|⟨q4,j5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,wax2,q0,q6,f1,j5]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,q0,g5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hX,lmu,xmu,g0x0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,q0]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases step53 r (1023) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (511) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q1,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases step53 r (819) with q1|q1
     ·rcases step53 i (0) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1,q6]
      ·rcases step53 r (818) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q4]
       ·rcases step53 w (1229) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,wax3,q0,q6,q4,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q1,q5]
     ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
      ·rcases h.highCash64 high with ⟨q4,j5⟩|q4|⟨q4,j5,f9,g1⟩|⟨q4,j5,f9,g1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,wax3,q0,q1,q6,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,wax3,q0,q1,q6,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,q0,q6,j5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,wax3,q0,f9]
      ·rcases step53 r (820) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,j2,j9,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,wax3,q0,q6,j2,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,wax3,q9,j1]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q9,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
      ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q4]
        ·rcases h.uCases with q5|⟨q5,j8,g7,g8,y6⟩
         ·rcases step53 T (3427) with j0|j0
          ·rcases splitGap53 h.modT (by decide) (856) with j6|j6
           ·rcases step53 p (3358) with f0|f0
            ·rcases step53 b (0) with f6|f6
             ·rcases step53 i (0) with g2|g2
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.pay.floor,lm,high.eq,high.w5,g0x0,wax0,f0,g2]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,lm,high.eq,g0x0,wax0,wax1,q7,q6,q4,q5,j6,f6,g2]
             ·rcases step53 p (3355) with g2|g2
              ·rcases step53 a (1) with d10x0|d10x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,un,ie,high.eq,g0x0,wax0,q7,q4,j6,f6,g2,d10x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d10x0,d11x0]
                ·rcases step53 k (1108) with d12x0|d12x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax1,eq7,q7,q6,q5,j6,f6,g2,d12x0]
              ·rcases step53 k (1108) with d10x0|d10x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d10x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax1,eq7,q7,q6,q5,j6,f0,f6,d10x0]
            ·rcases step53 b (0) with f6|f6
             ·rcases splitGap53 h.modT (by decide) (854) with g2|g2
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,lm,high.eq,g0x0,wax0,wax1,q7,q6,q4,q5,f6,g2]
              ·rcases step53 k (1109) with d10x0|d10x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,lm,high.eq,g0x0,wax0,wax1,q7,q6,q4,q5,f0,f6,d10x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,q7,q6,q5,f6,d10x0]
             ·rcases step53 k (1108) with g2|g2
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,g2]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax1,eq7,q7,q6,q4,q5,j6,f6,g2]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,j0,j6]
          ·rcases step53 k (1108) with j6|j6
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,j6]
           ·rcases step53 p (3355) with f0|f0
            ·rcases step53 b (0) with f6|f6
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,q6,q4,q5,j0,j6,f0,f6]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,q7,q6,q4,q5,j6,f6]
            ·rcases step53 b (0) with f6|f6
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,q6,q4,q5,j0,f0,f6]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax1,eq7,q7,q6,q4,q5,j6,f0,f6]
         ·rcases splitGap53 h.q.hp (by decide) (341) with j0|j0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,g7,j0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,q7,q6,j0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,f7]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,q0,q9,j1,j4,q1,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,j4,q6,j2,f4]
     ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
      ·rcases step53 b (0) with q6|q6
       ·rcases step53 i (0) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,q0,j4,q1,q6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q9,q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q9,q1,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q0,j1,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q0,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q9,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q9,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q9]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j1⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·rcases h.uCases with q6|⟨q6,j2,f1,j9,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (1023) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q4]
      ·rcases h.highCash64 high with ⟨q5,j8⟩|q5|⟨q5,j8,g7,g8⟩|⟨q5,j8,g7,g8⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q6,q5,j0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j6|j6
         ·rcases step53 r (2048) with f0|f0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j0,f0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j0,j6,f0]
         ·rcases step53 k (2048) with f0|f0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ya,lm,high.eq,g0x0,g0x1,y,q0,q9,j1,q6,j0,j6,f0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ya,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j0,j6,f0]
       ·rcases h.mains60 high with ⟨j0,f2⟩|⟨j0,f2,g3,g6⟩|⟨j0,f2,g3,g6⟩|⟨j0,f2,g3,g6,g9⟩|⟨j0,f2,g3,g6,g9⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j6|j6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q6,j0,j6]
         ·rcases step53 r (2048) with f0|f0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j6,f0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,q5,j6,f0]
        ·rcases step53 r (2048) with j6|j6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,q5,j6]
        ·rcases step53 w (4096) with j6|j6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,q4,g3,j6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,q0,q4,q5,f2,j6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q5,f2]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q5,f2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j8,g7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j8,j0]
        ·rcases step53 k (2048) with j6|j6
         ·rcases step53 i (0) with f0|f0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,q0,j8,j6,f0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,q0,q9,j1,q1,q6,q4,f0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j8,j6]
     ·rcases splitGap53 h.q.hp (by decide) (1024) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,f1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,g0x0,g0x1,y,q0,q9,j1,q1,j2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (1024) with q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,q1,q7,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q7,f5,q6]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost702x68q0:Rules53 .p 64 ⟨325684818,318866636,-306076545,79447481,170568519,-91180679,-68503524,0,16966941,5000,4545955,20000006000,-79060331,100,2725988,5451976,8634409⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q2,j3,f8⟩|⟨q3,q2,j3,f8,g4⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,q3,q2,j3,f8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,q3,q2,j3,f8,g4]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,erz,az,q3,q2,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,hz.hw,q3,q2,q0,q9]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,hz.hw,q3,q2,q1,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q3,q2,q0,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q3,q2,q8]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,h.oddLimit,ut,ay,erz,q3,q2,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q2,q8,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q2,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q2,j7,q8]
    ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,hz.hw,q3,q2,q6,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,hz.hw,q3,q2,q8,q6,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,hz.hw,q3,q2,q6,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,hz.hw,q3,q2,q6,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,vw]
    ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,hz.hw,q3,q2,q6,j5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q2,q8,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,hz.hw,q3,q2,q6,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,hz.hw,q3,q2,q6,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,vw]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.pay.pole.1,ut,rb,ez,erz,hz.hw,q3,q2,j3]
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ezr,erz,az,hz.hw,q3,q2,q0,q9]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,ez,ezr,q3,q2,q9]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q3,q2,j4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,h.oddLimit,ut,ay,ezr,erz,q3,q2,j4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q2,j1,j4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,erz,q3,q2,j4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,erz,q3,q2,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q2,j3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q2,j3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,q2,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,q3,q2,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,q2,j3]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q3,q2,j3,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ef,gr,her,q3,q2,j3,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,hg,q3,q2,j3,q0,q1,q7,f5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o6:=h.q.hc;have o8:=h.q.hi;have t3:=h.cz;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ie,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hs,hX,lmu,xmu,g0x0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,lmu,xmu,g0x0,y,q0]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases step53 r (63) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hw,g0x0,wax0,wax1,wax2,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1]
   ·rcases step53 r (51) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q0,q9]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
       ·rcases step53 r (42) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,q9,q1,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,j1,j4,q6,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,j4,q6,j2,f4]
     ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
      ·rcases step53 k (69) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,g0x0,wax0,q9,q1,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax1,eq7,j4,q1,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,q9,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,q9,j4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q9,j1,j4,f3,g5⟩
   ·rcases hb2 g0x0 with q1|⟨q1,q7⟩|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,g0x0,g0x1,y,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,g0x0,g0x1,y,q1,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,g0x0,g0x1,y,q0,q1]
   ·rcases hb2 g0x0 with q1|⟨q1,q7⟩|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,g5,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,g5,q1,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,g0x1,y,q0,q9,g5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j1⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,high.w2,g0x0,g0x1,y,q0,q9,j1,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PX248plainx0q3:Rules53 .p 256 ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q2,j3,f8⟩|⟨q3,q2,j3,f8,g4⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,q3,q2,j3,f8]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,q3,q2,j3,f8,g4]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,erz,az,hz.hw,q3,q2,q7]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·rcases h.cash67 with q6|⟨q6,j2⟩
     ·linarith only[q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,hz.hw,q3,q2,q0,j2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q3,q2,q0,q7]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith only[q1,q6]
     ·linarith only[q7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,j7,q8,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q2,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,ut,ezr,erz,hz.hw,q3,q2,q1,j7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q2,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q6]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith only[q1,q6]
     ·linarith only[q7,q6]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q2,q1,q8,q6,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q2,q1,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q2,q1,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q6,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q6,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,q8,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,j7,q8]
    ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q2,q1,q8,q6,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q2,q1,q8,q6,j5,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q2,q1,q8,q6,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q0,q8,q6,j2,f4,ve,vr]
    ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q2,q1,q8,q6,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,hz.hw,q3,q2,q1,q8,q6,j5,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,q3,q2,q1,q6,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q2,q1,q8,q6,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,q3,q2,q1,q6,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q2,q1,q8,q6,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,hz.hw,q3,q2,q1,q8,q6,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,q3,q2,q1,q6,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q3,q2,q1,q8,q6,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,q3,q2,q1,q6,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,re,rb,ezr,erz,az,hz.hw,q3,q2,j3]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,erz,az,hz.hw,q3,q2,q7]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ezr,erz,az,hz.hw,q3,q2,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q3,q2,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,j7,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q3,q2,q0,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,erz,q3,q2,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,uk,cm,hg,ie,q2,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,q2,j3]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,q3,q2,j3,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·linarith only[h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,cm,hg,ef,her,q3,q2,j3,q0,q1]
    ·rcases step53 r (257) with q6|q6
     ·linarith only[hg,q3,q0,q7,q8,q6]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,q3,q2,j3,q0,q1,q7,f5,q6]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o6:=h.q.hc;have o8:=h.q.hi;have t3:=h.cz;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t6,t3,o1,y8,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o3,o8,h.q.hv.2,h.bi,t6,t3,o1,ut,uv,hg,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t6,t3,o1,y8,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o8,h.q.hv.2,h.bi,t6,t3,o1,ut,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t6,t3,o1,y8,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o8,h.q.hv.2,h.bi,t6,t3,o1,ut,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j1,j4,f3,g5⟩
    ·linarith only[o6,o8,h.q.hs,h.bi,t3,o1,y8,re,uk,ur,hs,g0x0,wax0,wax1,wax2,q0]
    ·have vr:=hv q0
     linarith only[o6,o3,o8,h.bi,t6,t3,o1,y8,hs,g0x0,wax0,wax1,wax2,q0,g5,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o3,o8,o4,h.q.ha,t6,t3,o1,y8,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,q0]
   ·linarith only[o3,o8,h.bi,t6,t3,o1,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,q0]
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
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases step53 r (255) with q1|q1
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hw,g0x0,wax0,wax1,wax2,q0,q1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,wax3,q9,j1]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases step53 r (179) with q1|q1
     ·rcases step53 i (0) with q6|q6
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1,q6]
      ·rcases step53 r (178) with q4|q4
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q4]
       ·rcases step53 w (333) with q5|q5
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q6,q4,q5]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q1,q5]
     ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
      ·rcases h.highCash64 high with ⟨q4,j5⟩|q4|⟨q4,j5,f9,g1⟩|⟨q4,j5,f9,g1⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with q5|q5
        ·linarith only[h.q.he.2,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,q0,q1,q6,q4,q5]
       ·rcases splitGap53 h.q.hp (by decide) (89) with q5|q5
        ·linarith only[h.q.he.2,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q0,q1,q6,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q0,q6,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,q0,f9]
      ·rcases step53 r (180) with q4|q4
       ·linarith only[hg,high.eq,wax0,j2,j9,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q0,q6,j2,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q9,j1]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q7]
     ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
       ·rcases step53 r (170) with q4|q4
        ·linarith only[h.q.ha,hg,high.eq,q9,q1,q4]
        ·rcases step53 e (0) with q5|q5
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,q0,q9,j4,q6,q4,q5]
         ·rcases step53 p (2078) with j0|j0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,q0,q9,j4,j0]
          ·rcases step53 k (277) with j6|j6
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,q0,j1,q6,q4,q5,j0,j6]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax1,q0,j1,j4,q6,q4,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,j4,q6,j2,f4]
     ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
      ·rcases step53 b (0) with q6|q6
       ·rcases step53 i (0) with q4|q4
        ·rcases step53 k (277) with q5|q5
         ·linarith only[lm,high.eq,g0x0,wax0,q9,q1,q4,q5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax1,eq7,q0,j4,q1,q6,q5]
        ·linarith only[h.q.he.2,q9,q1,q4]
       ·linarith only[h.q.he.2,h.bi,q9,q1,q6]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q0,j1,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q0,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q9,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q9,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q9]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j1⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·rcases h.uCases with q6|⟨q6,j2,f1,j9,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with q4|q4
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q4]
      ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q9,j1,q1,q6,q4]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,j2,f1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q0,q9,j1,q1,q7,f5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
theorem pay71PX176plainx0q3:Rules53 .p 512 ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q2,j3,f8⟩|⟨q3,q2,j3,f8,g4⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q2,j3,f8]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q2,j3,f8,g4]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,av,ez,ezr,erz,hz.hw,q3,q2,q7]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·rcases h.cash67 with q6|⟨q6,j2⟩
     ·linarith only[q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,re,av,ez,ezr,erz,hz.hw,q3,q2,q0,j2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q2,q0,q7]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith only[q1,q6]
     ·linarith only[q7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,j7,q8,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q2,q1,j7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q3,q2,q6]
    ·rcases h.zero66 with q6|q6|q6|q6
     ·linarith only[q1,q6]
     ·linarith only[q7,q6]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q6,q5,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q6,j5,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q6,q5,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q2,q1,q8,q6,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q6,q5,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q6,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q6,q5,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,j7,q8]
    ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q1,q8,j5,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q4]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q1,q8,q6,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j8⟩|q5|q5|q5
       ·linarith only[q1,q5]
       ·linarith only[q7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q1,q8,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q2,q8,q6,j2,f4,ve,vr,q4]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·linarith only[q1,q6]
     ·linarith only[q7,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q2,q1,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,q8,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q1,q8,j2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q2,q1,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q2,q8,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·linarith only[q1,q4]
      ·linarith only[q7,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q2,q1,q8,q6,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q2,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,q8,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q2,q1,q4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,rb,ezr,erz,q3,q2,j3]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,re,av,ezr,erz,hz.hw,q3,q2,q7]
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩|⟨q1,q7,j7,q8⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,hz.hw,q3,q2,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q2,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q3,q2,q1,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q2,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q2,q1,j7,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q3,q2,q0,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q2,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q2⟩|⟨q3,q2,j3⟩|⟨q3,q2,j3⟩|⟨q3,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,ie,q2,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q2,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,q2,j3]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,q3,q2,j3,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·rcases h.bucket hg with q6|⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2⟩
     ·rcases h.uCases with q4|⟨q4,j5,f9,g1,y0⟩
      ·rcases step53 k (256) with q5|q5
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ef,her,q3,q2,j3,q6,q4,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,q3,q2,j3,q1,q6,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (256) with q5|q5
       ·linarith only[h.q.he.2,hg,hw,q0,f9,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,q3,q2,j3,q1,q6,j5,q5]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q2,j3,q0,q6,j2]
    ·rcases step53 r (513) with q6|q6
     ·linarith only[hg,q3,q0,q7,q8,q6]
     ·rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with q5|q5
       ·linarith only[h.q.he.2,q6,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q1,f5,q4,q5]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q2,j3,q0,q1,q7,f5,q4,j5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o1:=h.pay.pos;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o6:=h.q.hc;have o8:=h.q.hi;have t3:=h.cz;have t4:=h.bi;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[o6,o3,o8,t4,t6,t3,o1,y8,un,uv,hg,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o8,t4,t6,t3,o1,y8,un,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o6,o3,o8,o4,h.q.ha,t4,t6,t3,o1,y8,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o6,o3,o8,t4,t6,t3,o1,y8,un,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j1,j4,f3,g5⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[o6,o8,t4,t3,o1,y8,re,uk,ue,hk,g0x0,wax0,wax1,wax2,q0,q1]
     ·rcases h.uCases with q6|⟨q6,j2,f1,j9,f7⟩
      ·rcases step53 i (0) with q4|q4
       ·rcases step53 k (0) with q5|q5
        ·linarith only[o4,h.b0,t6,q1,q4,q5]
        ·linarith only[o6,o3,o8,t4,t3,o1,y8,hk,g0x0,wax0,wax1,wax2,q0,q1,q6,q5]
       ·linarith only[o6,o3,t6,t3,o1,y8,re,hk,hs,g0x0,wax0,wax1,wax2,q0,q6,q4]
      ·linarith only[o6,o3,o8,t4,t3,o1,uk,ur,hk,g0x0,wax0,wax1,wax2,q0,q6,j2]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[o3,vr,q1]
     ·linarith only[o6,o3,o8,t4,t6,t3,o1,y8,hs,g0x0,wax0,wax1,wax2,q0,g5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o3,o8,o4,h.q.ha,t4,t6,t3,o1,y8,av,cm,hs,hX,lmu,xmu,g0x0,y,q0]
   ·linarith only[o3,o8,t4,t6,t3,o1,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,q0]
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
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases step53 r (511) with q1|q1
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (255) with q6|q6
      ·linarith only[h.q.he.2,q1,q6]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,q6]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with q1|q1
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,wax3,q9,j1]
   ·rcases h.uCases with q0|⟨q0,q9,j1,j4,f3⟩
    ·rcases step53 r (358) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q6]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q6]
     ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q1,q6]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q4|q4
       ·linarith only[h.q.he.2,hg,high.eq,wax0,j2,j9,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q0,q6,j2,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q9,j1]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·rcases h.vCases with q6|⟨q6,j2,f1,j9,f7,f4⟩
       ·rcases splitGap53 h.modT (by decide) (430) with q4|q4
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,q7,q6,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,q4]
       ·linarith only[q0,f7]
     ·rcases step53 p (4213) with q1|q1
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,q0,q9,j1,j4,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,wax0,wax1,j1,j4,q1]
     ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4,q1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j4]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4⟩|⟨q0,q9,j1,j4,f3⟩|⟨q0,q9,j1,j4,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q0,j1,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q0,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q9,j4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q9,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q9]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j1⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases h.vCases with q1|⟨q1,q7,j7,q8,g0,f5⟩
    ·rcases h.uCases with q6|⟨q6,j2,f1,j9,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with q4|q4
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q4]
      ·rcases h.highCash64 high with ⟨q5,j8⟩|q5|⟨q5,j8,g7,g8⟩|⟨q5,j8,g7,g8⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
        ·linarith only[q6,q5,j0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j6|j6
         ·rcases step53 r (1024) with f0|f0
          ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j0,f0]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j0,j6,f0]
         ·rcases step53 k (1024) with f0|f0
          ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ya,lm,g0x0,g0x1,y,q0,q9,j1,q1,q6,j0,j6,f0]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ya,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j0,j6,f0]
       ·rcases h.mains60 high with ⟨j0,f2⟩|⟨j0,f2,g3,g6⟩|⟨j0,f2,g3,g6⟩|⟨j0,f2,g3,g6,g9⟩|⟨j0,f2,g3,g6,g9⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j6|j6
         ·linarith only[q6,j0,j6]
         ·rcases step53 r (1024) with f0|f0
          ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j6,f0]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,q5,j6,f0]
        ·rcases step53 r (1024) with j6|j6
         ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,q0,q9,j1,q6,q4,j6]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,q5,j6]
        ·rcases step53 k (1024) with j6|j6
         ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,q0,q4,q5,f2,j6]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,q0,q9,j1,q1,q6,q4,j6]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,q5,f2]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,q5,f2]
       ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j8,g7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·linarith only[ay,j8,j0]
        ·rcases step53 k (1024) with j6|j6
         ·rcases step53 i (0) with f0|f0
          ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,q0,j8,j6,f0]
          ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,q0,q9,j1,q1,q6,q4,f0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q6,j8,j6]
     ·rcases splitGap53 h.q.hp (by decide) (512) with q4|q4
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,f1,q4]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,g0x0,g0x1,y,q0,q9,j1,q1,j2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (512) with q6|q6
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,q1,q7,q6]
     ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,q0,q9,j1,q1,q7,f5,q6]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
