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
theorem pay72PriceProofF12863x399:Rules53 .f 1024 ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases splitGap53 h.modT (by decide) (514) with q2|q2
     ·rcases step53 w (0) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.floor,re,av,ur,ezr,erz,t0,y0,q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,av,ezr,erz,az,t0,y0,q5,q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,av,ezr,erz,t0,y0,q2]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,av,ezr,erz,az,t0,y0,q3,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,q3,q1,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,j3,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.floor,ut,ez,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,t0,y0,q1,q2,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q6,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,q1,j3,q6]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q2,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,hz.hw,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q6,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·linarith only[h.q.hv.1,ez,kwz,tf,q2]
     ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q3,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,y0,q3,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q1,q0,f5,f3,ve]
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,tf,q5,q2]
     ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.pos,ut,ez,kwz,y0,q3,q1,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,ut,kwz,y0,q3,q1,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (128) with q4|q4
       ·linarith only[tf,q5,q0,ve,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q5,q0,f3,ve,q4]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,j0,j9,f4,g5⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,q3,q7,q2,q0]
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,uk,tf,y0,q7,q5,q2,j9,q4]
       ·rcases h.neg hz with q9|⟨q9,f0⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j1|j1
         ·linarith only[um,q4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,uk,y0,q7,q0,q9,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,kwz,y0,q7,q5,j9,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j5⟩|⟨j7,j5⟩
  ·rcases hf with q3|q3
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,j5,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,j7,j5,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,ef,gr,her,hw,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o9:=h.q.he.2;have t2:=h.q.hv.2;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,h.q.ha,w3,w4,w0,o7,o4,un,av,hg,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[t3,o9,t5,t2,w3,w4,w0,o7,o4,uv,hg,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,h.q.ha,w3,w4,w0,o7,o4,un,av,hg,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t3,o9,t5,t2,w3,w4,w0,o7,o4,uv,hg,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,h.q.ha,w3,w4,w0,o7,o4,un,av,hg,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t3,o9,t5,t2,w3,w4,w0,o7,o4,uv,hg,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases h.vCases with q3|⟨q3,q7,j4,j2,f7,y1⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·rcases step53 w (0) with q2|q2
      ·linarith only[t3,t5,h.q.hr,w3,w0,o7,re,ut,hk,g0x0,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[t3,o9,w3,w4,w0,o7,re,ut,hs,g0x0,wax0,wax1,wax2,q3,q1,q2]
     ·rcases h.uCases with q2|⟨q2,j0,j9,f4,g5⟩
      ·linarith only[t3,o9,w3,w4,w0,o7,re,ue,hs,g0x0,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[t3,o9,t2,w3,w0,o7,uk,ur,hk,g0x0,wax0,wax1,wax2,q3,q5,q2,j9]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[o9,vr,q1]
     ·linarith only[t3,o9,t5,w3,w4,w0,o7,o4,hs,g0x0,wax0,wax1,wax2,q3,y1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[o9,t5,h.q.ha,w3,w4,w0,o7,o4,un,av,cm,hs,hX,lmu,xmu,g0x0,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o9,t5,t2,w3,w4,w0,o7,o4,uv,cm,hs,lmu,xmu,g0x0,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith only[g0x0,q2]
     ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
      ·rcases h.cash67 with q4|⟨q4,j8⟩
       ·rcases step53 w (0) with q9|q9
        ·linarith only[t5,h.q.hr,w3,w0,o7,re,ut,hk,xmu,g0x0,y,q1,q5,j0,q0,q4,q9]
        ·linarith only[o9,w3,w4,w0,o7,re,ut,hs,xmu,g0x0,y,q1,q5,j0,q0,q4,q9]
       ·rcases h.uCases with q9|⟨q9,f0,f2,f6,g9⟩
        ·linarith only[o9,w3,w4,w0,o7,re,ue,hs,xmu,g0x0,y,q1,q5,j0,q0,q4,q9]
        ·linarith only[o9,t2,w3,w0,o7,uk,ur,hk,xmu,g0x0,y,q1,q5,j0,q0,j8,q9,f2]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
       ·linarith only[o9,vr,q4]
       ·linarith only[o9,t5,w3,w4,w0,o7,o4,hs,xmu,g0x0,y,q1,q5,j0,q0,f3,q4]
     ·linarith only[o9,t5,w3,w4,w0,o7,ut,uv,ue,hs,rv,xmu,y,q1,q5,q2,j0]
     ·linarith only[o9,t5,w3,w4,w0,o7,ut,uv,ue,hs,rv,xmu,y,q1,q5,q2,j0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q3|q3
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (357) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,q1,q2]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,q3,q5,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,g0x0,wax0,wax1,wax2,q3]
   ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2,f7⟩|⟨q3,q7,j4,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q2]
      ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
       ·rcases h.uCases with q4|⟨q4,j8,g7,g6,g8⟩
        ·rcases step53 T (1379) with q9|q9
         ·rcases step53 p (1295) with j1|j1
          ·rcases step53 k (852) with j6|j6
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,j6]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q4,q9,j1,j6]
          ·rcases splitGap53 h.modT (by decide) (344) with j6|j6
           ·rcases step53 a (0) with f1|f1
            ·rcases splitGap53 h.modT (by decide) (343) with f9|f9
             ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.b0,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q4,f9]
             ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q4,f1,f9]
            ·rcases step53 i (0) with f9|f9
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q4,f1,f9]
             ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q0,q4,j6,f9]
           ·linarith only[un,q9,j6]
         ·rcases step53 k (852) with j1|j1
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,j1]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q0,q4,q9,j1]
        ·rcases splitGap53 h.q.hp (by decide) (341) with q9|q9
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,g7,q9]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,q0,q9]
       ·linarith only[q3,g0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
     ·rcases step53 p (3358) with q2|q2
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2,q2]
      ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
       ·rcases step53 a (0) with q4|q4
        ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,j2,q1,q0,q4]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,j4,j2,q2,q0,q4]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j2,q0,q8,f3]
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·rcases h.highCash64 high with ⟨q2,j0⟩|q2|⟨q2,j0,j9,f4⟩|⟨q2,j0,j9,f4⟩
      ·linarith only[q3,q2]
      ·rcases step53 i (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,j2,q1,q2,q0]
       ·linarith only[h.q.he.2,q7,q1,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q1,j0,j9,f4]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q3,q7,q1,f4]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2,f7⟩|⟨q3,q7,j4,j2,f7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q3,q7,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q3,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q3,q7,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q3,q7,j2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q3|⟨q3,q7⟩|q3
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,la,high.eq,g0x0,g0x1,y,q3]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,la,high.eq,g0x0,g0x1,y,q3,q7]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay72PriceProofF12863x411tr11 {P:ℤ} (hp0:2048≤P):Rules53 .f P ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ue,yn,ezr,t0,l0,y0]
  ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.floor,re,un,ur,hmin,ezr,erz,az,hz.hw,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,un,hmin,ez,ezr,erz,az,hz.hw,t0,y0,q3,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,hmin,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,re,ut,hmin,erz,t0,y0,q1,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,hmin,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q2,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,hmin,ezr,erz,t0,y0,q1,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,hmin,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,hz.hw,t0,y0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,re,ut,hmin,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,t0,y0,j3,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,re,un,ue,hmin,ezr,hz.hw,t0,y0,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,t0,y0,j3,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,re,ut,ue,hmin,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,t0,y0,j3,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,hmin,ez,ezr,erz,t0,y0,q1,j3,q6]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,re,ut,ue,hmin,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,hmin,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,hmin,ez,ezr,hz.hw,t0,y0,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,re,ut,ue,hmin,ezr,erz,t0,y0,q1,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,hmin,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,re,un,ue,hmin,ezr,hz.hw,t0,y0,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,hmin,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,t0,y0,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,re,un,ue,hmin,ezr,hz.hw,t0,y0,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,hmin,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,re,ut,ue,hmin,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,hz.hw,t0,y0,q2]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,uk,hmin,ez,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j5⟩|⟨j7,j5⟩
  ·rcases hf with q3|q3
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,j7,j5,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,j7,j5,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,j7,j5,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,j7,j5,q1]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hmin,ie,gr,her,j7,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o9:=h.q.he.2;have t3:=h.q.hc;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.oddLimit;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,t7,w3,w4,w0,o7,o4,un,av,hmin,hg,hs,lmu,wax0,wax1,q3]
    ·linarith only[t3,o9,t5,w3,w0,o7,o4,un,uv,hmin,hg,hk,hs,lmu,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,t7,w3,w4,w0,o7,o4,un,av,hmin,hg,hs,wax0,wax1,wax3,q3]
    ·linarith only[t3,o9,t5,w3,w0,o7,o4,un,uv,hmin,hg,hk,hs,wax0,wax1,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,t7,w3,w4,w0,o7,o4,un,av,hmin,hg,hs,lmu,wax0,wax3,q3]
    ·linarith only[t3,o9,t5,w3,w0,o7,o4,un,uv,hmin,hg,hk,hs,lmu,wax0,wax3,q3]
   ·rcases h.vCases with q3|⟨q3,q7,j4,j2,f7,y1⟩
    ·linarith only[t3,t5,w3,w4,w0,o7,o4,t8,ur,ue,yn,hmin,hk,g0x0,wax0,wax2,q3]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[o9,vr,q1]
     ·linarith only[t3,t5,w3,w4,w0,o7,o4,hmin,ie,hk,g0x0,wax0,wax2,q3,y1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[o9,t5,w3,w4,w0,o7,un,ut,av,ue,cm,hmin,hs,rv,lmu,g0x0,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o9,t5,w3,w0,o7,o4,un,uv,cm,hmin,hk,hs,lmu,g0x0,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith only[hmin,g0x0,q2]
     ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
      ·linarith only[t5,h.q.hK,w3,w0,o7,o4,ur,ue,hmin,hk,g0x0,y,q3,q1,q5,j0,q0]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
       ·linarith only[o9,vr,q4]
       ·linarith only[t5,w3,w4,w0,o7,o4,hmin,ie,hk,g0x0,y,q1,q5,j0,q0,f3,q4]
     ·linarith only[h.q.hH,t3,h.q.hL,h.q.hX,h.q.he.1,o9,t5,h.q.hv.1,h.q.hv.2,h.q.hr,t7,h.q.hK,h.q.hs,w3,h.bi,w4,w0,h.limit,o7,o4,h.pay.floor,t8,re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb,hmin,hg,ie,hk,hs,hL,hX,rv,lmu,xmu,g0x0,y,q3,q1,q5,q2,j0]
     ·linarith only[h.q.hH,t3,h.q.hL,h.q.hX,h.q.he.1,o9,t5,h.q.hv.1,h.q.hv.2,h.q.hr,t7,h.q.hK,h.q.hs,w3,h.bi,w4,w0,h.limit,o7,o4,h.pay.floor,t8,re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb,hmin,hg,ie,hk,hs,hL,hX,rv,lmu,xmu,g0x0,y,q3,q1,q5,q2,j0]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-718) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (922) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,high.eq,wax0,wax1,q3,q1]
     ·rcases splitMultiple53 h4 (by decide) (384) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,ie,g0x0,wax0,wax1,q1,q2]
      ·rcases splitMultiple53 hgap (by decide) (102) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,ie,high.eq,wax0,wax1,q2,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,la,high.eq,wax0,wax1,q3]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,la,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2,f7⟩|⟨q3,q7,j4,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q3,q1]
     ·rcases splitGap53 h.modT (by decide) (686) with q2|q2
      ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
       ·rcases step53 i (0) with q4|q4
        ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.floor,av,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q4]
        ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.cz,av,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q0,q4]
       ·linarith only[q3,g0]
      ·rcases splitMultiple53 h4 (by decide) (768) with q0|q0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q0]
       ·rcases splitMultiple53 hgap (by decide) (342) with q4|q4
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q0,q4]
        ·rcases splitMultiple53 hwke (by decide) (2224) with q9|q9
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,q4,q9]
         ·rcases splitMultiple53 hkpe (by decide) (428) with j1|j1
          ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,q4,q9,j1]
          ·rcases splitMultiple53 hgap (by decide) (343) with j6|j6
           ·rcases h.vCases with f1|⟨f1,o0,o1,o2,y4,o3⟩
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j1,j6,f1]
            ·linarith only[un,q2,y4]
           ·rcases splitMultiple53 hkpe (by decide) (429) with f1|f1
            ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,j6,f1]
            ·rcases splitMultiple53 hgap (by decide) (344) with f9|f9
             ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
              ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,f1,f9,d10x0]
              ·linarith only[un,q2,d10x4]
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,f9,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,f9,d10x0,d11x0]
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·rcases h.vCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4,d14x5⟩
                  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,d11x0,d13x0,d14x0]
                  ·linarith only[un,q2,d14x4]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d13x0,d14x0]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d15x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·linarith only[g0x0,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·rcases h.vCases with d19x0|⟨d19x0,d19x1,d19x2,d19x3,d19x4,d19x5⟩
                       ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,d17x0,d18x0,d19x0]
                       ·linarith only[un,q2,d19x4]
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d19x0,d20x0]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·linarith only[h.q.he.2,hg,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·rcases h.vCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4,d23x5⟩
                           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,d21x0,d22x0,d23x0]
                           ·linarith only[un,d18x0,d23x4]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.floor,un,av,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d18x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·rcases h.vCases with d25x0|⟨d25x0,d25x1,d25x2,d25x3,d25x4,d25x5⟩
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,d23x0,d24x0,d25x0]
                             ·linarith only[un,d18x0,d25x4]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·rcases h.vCases with d27x0|⟨d27x0,d27x1,d27x2,d27x3,d27x4,d27x5⟩
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,d25x0,d26x0,d27x0]
                               ·linarith only[un,d18x0,d27x4]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,d26x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hgap (by decide) (355) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,d28x0,d29x0]
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,d29x0]
                   ·rcases h.vCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4,d16x5⟩
                    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,d14x0,d15x0,d16x0]
                    ·linarith only[un,q2,d16x4]
    ·rcases step53 p (6773) with q1|q1
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,hmin,ie,high.eq,g0x0,wax0,wax1,wax2,q3,j4,j2,q1]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q2|q2
      ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
       ·rcases step53 i (0) with q4|q4
        ·linarith only[h.q.hc,h.q.ha,h.b0,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q3,j4,j2,q0,q4]
        ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q1,q2,q0,q4]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,j2,q0,q8,f3]
      ·rcases splitMultiple53 hkpe (by decide) (430) with q0|q0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,q7,j2,q2,q0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,j4,j2,q0]
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,q5]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.floor,ut,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.floor,ut,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay72PriceProofF12863x359textrar2:Rules53 .f 256 ⟨10068064862,1407499202,-16184286548,631282750,11575313039,-12206595389,-611244823,0,1015828800,40000000120,548203406,986766321,-6910913823,10,615478432,718944077,76405602⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,re,un,ue,yn,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,t0,y0,q3,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q3,q1,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,j3,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q6,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,q1,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,j3,q6]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q2,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q6,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,t0,y0,q1,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·linarith only[h.q.hv.1,ez,kwz,tf,q2]
     ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.bi,h.cz,h.pay.pos,ut,ez,y0,q3,q1,q0,q4]
       ·rcases h.zeros60 with ⟨q9,f0⟩|⟨q9,f0⟩|⟨q9,f0,f2,f6⟩|⟨q9,f0,f2,f6⟩|⟨q9,f0,f2,f6⟩|⟨q9,f0,f2,f6⟩|⟨q9,f0,f2,f6⟩
        ·linarith only[q3,q9]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
         ·rcases step53 w (0) with j6|j6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,q3,q2,q0,q4,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,ay,ez,tf,y0,q3,f0,j1,j6]
         ·rcases step53 w (0) with j6|j6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,y0,q3,q2,q0,q4,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q3,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q3,f0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,tf,y0,q3,f0,f2,f6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q3,f0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,tf,y0,q3,f0,f2,f6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,tf,y0,q3,f0,f2,f6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q1,q0,f5,f3,ve]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,tf,q5,q2]
     ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,q3,q1,q5,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q3,q1,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (32) with q4|q4
       ·linarith only[tf,q5,q0,ve,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q5,q0,f3,ve,q4]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,j0,j9,f4,g5⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q3,q2,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ez,kwz,y0,q7,q2,q4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,y0,q7,q2,q0,q4,q9]
     ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,uk,ez,tf,y0,q7,q5,q2,j9,q0,q4]
       ·rcases h.neg hz with q9|⟨q9,f0⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j1|j1
         ·linarith only[um,q4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,tf,y0,q7,q2,q9,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,um,ez,kwz,y0,q7,q5,j9,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j5⟩|⟨j7,j5⟩
  ·rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases hf with q1|q1
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,hg,ie,lf,j5,q3,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,j7,j5,q3,q1]
   ·rcases hf with q1|q1
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.floor,av,uk,cm,hg,ie,j5,j4,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,ie,j7,j5,q3,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o8:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have t6:=h.q.hr;have w0:=h.cz;have w1:=h.bi;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t6;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t3,o8,t1,h.q.ha,w1,w4,w0,o7,o4,av,hg,ie,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[t3,o8,t5,w1,w4,w0,o7,um,ut,hg,ie,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o8,t1,h.q.ha,w1,w4,w0,o7,o4,av,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t3,o8,t5,w1,w4,w0,o7,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o8,t1,h.q.ha,w1,w4,w0,o7,o4,av,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t3,o8,t5,w1,w4,w0,o7,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t3,o8,t5,t6,w1,w4,w0,o7,o4,ur,ie,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[o8,t1,h.q.ha,w1,w4,w0,o7,o4,av,cm,ie,hs,hX,lmu,xmu,g0x0,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o8,t5,w1,w4,w0,o7,um,ut,cm,ie,hs,lmu,xmu,g0x0,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o8,t5,t6,w1,w4,w0,o7,o4,ur,ie,hs,xmu,g0x0,y,q1,q5,j0]
     ·linarith only[o8,t5,t6,w1,w4,w0,o7,o4,ur,ie,hs,xmu,y,q1,q5,q2,j0]
     ·linarith only[o8,t5,t6,w1,w4,w0,o7,o4,ur,cm,ie,hs,xmu,y,q3,q1,j0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,q3]
    ·rcases h.uCases with q1|⟨q1,q5,j3,q6,g1⟩
     ·rcases h.highCash64 high with ⟨q2,j0⟩|q2|⟨q2,j0,j9,f4⟩|⟨q2,j0,j9,f4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,ie,high.eq,wax0,wax1,wax2,q1,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,wax2,q5,j3]
   ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2,f7⟩|⟨q3,q7,j4,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q7,q2]
      ·rcases step53 p (798) with q0|q0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q7,j2,q1,q0]
       ·rcases h.vCases with q4|⟨q4,j8,g7,g6,g8,g3⟩
        ·rcases step53 k (213) with q9|q9
         ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,j4,q1,q2,q0,q4,q9]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,q3,j2,q1,q2,q4,q9]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q1,q4,j8]
     ·rcases h.highCash64 high with ⟨q2,j0⟩|q2|⟨q2,j0,j9,f4⟩|⟨q2,j0,j9,f4⟩
      ·linarith only[q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q3,j2,q1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
       ·linarith only[ay,j0,q0]
       ·rcases step53 p (829) with q4|q4
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q1,f4,q4]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j0,q4]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j4,q1,f4]
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2,f7⟩|⟨q3,q7,j4,j2,f7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q3,q7,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,q3,q7,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q3,q7,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q3,q7,j2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay72PriceProofF12863x398:Rules53 .f 1024 ⟨19521337131,19580484245,-21861169270,4277161411,13560663989,-17837809400,-1398465390,0,2960301495,30000005000,396521403,593631317,-9229656991,30000000100,716985997,372491264,174808174⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.floor,av,ue,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,t0,y0,q3,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,j3,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,q1,q2,q8,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,j3,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,h.cz,ut,av,erz,t0,y0,q1,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q6,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,q1,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,re,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,re,ut,erz,t0,y0,q1,q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,t0,y0,q1,j3,q6]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,q1,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,q1,j0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q1,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,ez,kz,kwz,y0,q3,q2]
     ·rcases h.neg hz with q0|⟨q0,q8⟩
      ·rcases h.vCases with q4|⟨q4,j8,g7,g6,g8,g3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,y0,q3,q1,q2,q4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q0,q4,g6,g3,ve]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,ut,ez,y0,q3,q1,q2,q0,q8]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,j0,j9,f4,g5⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q3,q2,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ez,kwz,y0,q7,q2,q4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,y0,q7,q2,q0,q4,q9]
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases step53 T (15) with q4|q4
       ·rcases h.neg hz with q9|⟨q9,f0⟩
        ·rcases step53 T (10) with j1|j1
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,uk,tf,y0,q7,q5,q2,j9,q0,j1]
         ·rcases splitGap53 h.modT (by decide) (2) with j6|j6
          ·linarith only[um,j1,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,uk,y0,q7,q2,q0,q9,j6]
        ·rcases splitGap53 h.modT (by decide) (3) with j1|j1
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j6|j6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,um,kwz,y0,q7,q5,j9,q9,j1,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,um,kwz,y0,q7,q5,j9,q0,q9,j1,j6]
         ·linarith only[q2,q4,j1]
       ·rcases splitGap53 h.modT (by decide) (3) with q9|q9
        ·linarith only[um,q4,q9]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j1|j1
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,uk,kwz,y0,q7,q9,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,uk,y0,q7,q0,q9,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j5⟩|⟨j7,j5⟩
  ·rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,j5,q3,q1,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,j7,j5,q3,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,j7,j5,q3,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,j7,j5,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j5,q3,q7,q2,q0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,j7,j5,q3,q7,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j7,j5,q3,q0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,j7,j5,q3,q7,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,her,j7,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o8:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t3,o8,t5,t1,h.q.ha,w3,w4,w0,o7,o4,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[t3,o8,t5,w3,w4,w0,o7,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o8,t5,t1,h.q.ha,w3,w4,w0,o7,o4,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t3,o8,t5,w3,w4,w0,o7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o8,t5,t1,h.q.ha,w3,w4,w0,o7,o4,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t3,o8,t5,w3,w4,w0,o7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t3,o8,t5,h.q.hs,w3,w4,w0,o7,o4,ur,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t5,t1,h.q.ha,h.q.hs,w3,w4,w0,o7,o4,av,cm,ie,hs,lmu,xmu,g0x0,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o8,t5,w3,w4,w0,o7,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o8,t5,h.q.hs,w3,w4,w0,o7,o4,ur,hk,rv,xmu,g0x0,y,q1,q5,j0]
     ·linarith only[o8,t5,h.q.hs,w3,w4,w0,o7,o4,ur,hk,rv,xmu,y,q1,q5,q2,j0]
     ·linarith only[o8,t5,w3,w4,w0,o7,o4,ur,cm,ie,hk,rv,xmu,y,q3,q1,j0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q3|q3
    ·rcases step53 r (716) with q1|q1
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q5,j3,q6,g1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q3,q1]
     ·rcases step53 r (718) with q2|q2
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q3,j3,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax1,wax2,q1,q5,q2]
   ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2,f7⟩|⟨q3,q7,j4,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (341) with q2|q2
      ·rcases splitGap53 h.modT (by decide) (343) with q0|q0
       ·rcases step53 r (682) with q4|q4
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q4]
        ·rcases h.vCases with q9|⟨q9,f0,f2,f6,g9,y5⟩
         ·rcases h.uCases with j1|⟨j1,y6,y2,y8,y9⟩
          ·rcases splitGap53 h.modT (by decide) (342) with j6|j6
           ·rcases step53 p (1346) with f1|f1
            ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q4,q9,j1,j6,f1]
            ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q4,q9,j1,f1]
           ·rcases step53 k (853) with f1|f1
            ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q0,q4,q9,j1,f1]
            ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,g0x0,wax0,wax1,wax2,q5,q2,q0,q4,q9,j1,f1]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q2,y2]
         ·linarith only[q3,g9]
       ·rcases step53 r (682) with q4|q4
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q4]
        ·rcases h.vCases with q9|⟨q9,f0,f2,f6,g9,y5⟩
         ·rcases h.uCases with j1|⟨j1,y6,y2,y8,y9⟩
          ·rcases step53 p (1310) with j6|j6
           ·rcases step53 i (0) with f1|f1
            ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q2,q4,j6,f1]
            ·rcases step53 T (1379) with f9|f9
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q4,j1,f1,f9]
             ·rcases step53 k (852) with d10x0|d10x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q9,j1,f1,d10x0]
           ·rcases step53 i (0) with f1|f1
            ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q4,q9,j1,f1]
            ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q9,j1,j6,f1]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q2,y2]
         ·linarith only[un,q0,g9]
      ·rcases h.uCases with q0|⟨q0,q8,f8,f5,g0⟩
       ·rcases step53 p (1328) with q4|q4
        ·rcases step53 T (1364) with q9|q9
         ·rcases step53 k (853) with j1|j1
          ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q5,q4,q9,j1]
          ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,q0,q4,q9,j1]
         ·rcases step53 k (853) with j1|j1
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q0,j1]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q0,q4,j1]
        ·rcases step53 k (853) with q9|q9
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,q2,q0,q4,q9]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,ay,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q0,j1]
          ·rcases step53 T (1371) with j6|j6
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q2,q0,q9,j6]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q9,j6]
       ·rcases step53 k (853) with q4|q4
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
         ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q2,q4,q9]
         ·rcases step53 r (684) with j1|j1
          ·linarith only[h.q.hv.1,ya,hg,ie,lm,q2,q9,j1]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,q4,j1]
        ·rcases step53 r (684) with q9|q9
         ·linarith only[hg,high.eq,wax0,f8,q4,q9]
         ·rcases splitGap53 h.q.hp (by decide) (342) with j1|j1
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q4,q9,j1]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,q5,q0,q4,j1]
    ·rcases splitGap53 h.q.hp (by decide) (341) with q1|q1
     ·rcases step53 r (682) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q7,q2]
      ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
       ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j4,j2,q1,q2,q0]
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q1,q0,q8]
     ·rcases h.vCases with q2|⟨q2,j0,j9,f4,g5,y3⟩
      ·rcases h.highCash64 high with ⟨q0,q8⟩|q0|⟨q0,q8,f8,f5⟩|⟨q0,q8,f8,f5⟩
       ·linarith only[q3,q0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,j2,q1,q2,q0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·linarith only[ay,q8,q4]
        ·rcases step53 p (3389) with q9|q9
         ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q1,q2,f5,q9]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q2,q8,q9]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q1,q2,f8,f5]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q1,q2,j0,y3]
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·rcases step53 k (853) with q2|q2
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q7,q1,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,ut,hg,high.eq,wax0,wax1,wax2,q3,j4,j2,q1,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay72PriceProofF12863x294tsvr0:Rules53 .f 128 ⟨40000003000,39961953943,-39999997000,7905604306,26821374522,-34726978427,-2640439040,0,5534909292,34610869473,872379563,2243617817,-18139819388,10,1450425309,812157269,330054885⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,un,ut,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩
    ·linarith only[q3,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,rb,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q5,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q3,j3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q5,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q5,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q3,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q2,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q3,j3,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q2,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q3,q2,q8,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q3,q2,q4,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q3,j3,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q3,q6,q2,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q3,q2,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q3,q2,q4,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q3,j3,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,ezr,erz,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q6,q2,q8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,erz,t0,y0,q3,q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,j3,q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,q3,j3,q6]
    ·rcases h.noGPay with q2|⟨q2,j0⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
     ·linarith only[q3,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q5,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,q3,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q3,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q3,q8,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q3,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q0]
    ·rcases h.noGPay with q2|⟨q2,j0⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
     ·linarith only[q3,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q5,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q3,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q3,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,q8,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith only[q3,q4]
       ·linarith only[q5,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q3,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q3,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,j8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,erz,t0,y0,q5]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,kz,kwz,y0,q3,q2]
     ·rcases h.neg hz with q0|⟨q0,q8⟩
      ·rcases h.vCases with q4|⟨q4,j8,g7,g6,g8,g3⟩
       ·rcases h.zeros60 with ⟨q9,f0⟩|⟨q9,f0⟩|⟨q9,f0,f2,f6⟩|⟨q9,f0,f2,f6⟩|⟨q9,f0,f2,f6⟩|⟨q9,f0,f2,f6⟩|⟨q9,f0,f2,f6⟩
        ·linarith only[q3,q9]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
         ·rcases step53 w (0) with j6|j6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,q3,q1,q2,q4,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.so,h.cz,h.pay.pos,ut,ay,ez,y0,q3,q1,q4,f0,j1,j6]
         ·rcases step53 w (0) with j6|j6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,q3,q1,q2,q4,j6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q3,j6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q3,q4,f0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q3,q4,f0,f2,f6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q3,q4,f0,f2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q3,q4,f0,f2,f6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,ut,ez,tf,y0,q3,q4,f0,f2,f6]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q0,q4,g6,g3,ve]
      ·rcases h.vCases with q4|⟨q4,j8,g7,g6,g8,g3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q3,q1,q2,q0,q4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,q8,q4,g3,ve]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,j0,j9,f4,g5⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q3,q2,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.so,h.cz,h.pay.pos,kwz,y0,q7,q2,q4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,y0,q7,q2,q0,q4,q9]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases step53 T (15) with q4|q4
       ·rcases h.neg hz with q9|⟨q9,f0⟩
        ·rcases step53 T (10) with j1|j1
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,tf,y0,q7,q5,q2,j9,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q7,q0,q9,j1]
        ·rcases splitGap53 h.modT (by decide) (3) with j1|j1
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,um,kwz,y0,q7,q5,j9,q0,q9,j1]
         ·linarith only[q2,q4,j1]
       ·rcases splitGap53 h.modT (by decide) (3) with q9|q9
        ·linarith only[um,q4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,kwz,y0,q7,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j5⟩|⟨j7,j5⟩
  ·rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,hg,j5,q1,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j7,j5,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,j7,j5,q3,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j7,j5,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j5,q3,q7,q2,q0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,j7,j5,q3,q7,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j7,j5,q3,q0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,j7,j5,q3,q7,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,j7,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o9:=h.q.he.2;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,h.q.hv.1,h.q.ha,w1,w0,o7,o4,av,hg,hk,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[t3,o9,t5,w1,w0,o7,o4,un,uv,hg,hk,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,h.q.hv.1,h.q.ha,w1,w0,o7,o4,av,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t3,o9,t5,w1,w0,o7,o4,un,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t3,o9,t5,h.q.hv.1,h.q.ha,w1,w0,o7,o4,av,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t3,o9,t5,w1,w0,o7,o4,un,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t3,t5,h.q.hs,w1,w0,o7,o4,ur,ue,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t5,h.q.hs,w1,w0,o7,o4,re,un,av,cm,hk,hs,rv,lmu,xmu,g0x0,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o9,t5,w1,w0,o7,o4,un,uv,cm,hk,hs,lmu,xmu,g0x0,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith only[g0x0,q2]
     ·linarith only[t5,h.q.hs,w1,w0,o7,o4,ur,ue,hk,hs,rv,xmu,g0x0,y,q1,q5,j0]
     ·linarith only[t5,h.q.hs,w1,w0,o7,o4,ur,ue,hk,hs,rv,xmu,y,q1,q5,q2,j0]
     ·linarith only[t5,h.q.hs,w1,w0,o7,o4,ur,ue,cm,hk,hs,rv,xmu,y,q1,q5,j0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q3|q3
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,q3]
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·rcases h.uCases with q2|⟨q2,j0,j9,f4,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
       ·linarith only[h.q.he.2,q3,q0]
       ·rcases step53 a (0) with q4|q4
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q3,q1,q2,q0,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q1,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q1,j0,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q1,q5,g2]
   ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2,f7⟩|⟨q3,q7,j4,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5]
    ·rcases h.high72 high with ⟨q1,q5⟩|q1|⟨q1,q5,j3⟩|⟨q1,q5,j3⟩
     ·linarith only[q3,q1]
     ·rcases h.vCases with q2|⟨q2,j0,j9,f4,g5,y3⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2,q1,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j2,q1,q2,y3]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
      ·rcases step53 p (378) with q0|q0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q7,j3,q2,q0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hg,high.eq,high.w2,wax0,wax1,wax2,q3,j4,q2,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j4,j3,q2]
     ·rcases step53 p (378) with q2|q2
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j4,j3,q2]
      ·rcases h.vCases with q0|⟨q0,q8,f8,f5,g0,f3⟩
       ·rcases step53 b (0) with q4|q4
        ·rcases step53 i (0) with q9|q9
         ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,j4,j3,q0,q4,q9]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q2,q0,q4,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q2,q0,q4]
       ·linarith only[h.q.he.2,h.q.hi,high.w2,q5,q0,q8]
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·rcases h.high72 high with ⟨q2,j0⟩|q2|⟨q2,j0,j9⟩|⟨q2,j0,j9⟩
      ·linarith only[q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2,q1,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q1,j0,j9]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,q1,j9]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q1,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF128x68p836a443d35:Rules53 .f 128 ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩|⟨q1,q5,j3,q6⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,t0,y0,q3,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,j3,q6,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ezr,erz,hz.hw,t0,y0,j3,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,q1,q6,q0,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q2,q4,j8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q8,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q0,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q2,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q0,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q4]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q2,q0,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,j3,q2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,q1,j3,q6]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q2,j0,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,t0,y0,q1,q6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,t0,y0,q1,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,t0,y0,q1,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q0,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,j0,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,t0,y0,q1,q6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,t0,y0,q1,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,t0,y0,q1,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,q6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,kz,kwz,y0,q3,q2]
     ·rcases h.neg hz with q0|⟨q0,q8⟩
      ·rcases h.vCases with q4|⟨q4,j8,g7,g6,g8,g3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,y0,q3,q1,q2,q4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q0,q4,g6,g3,ve]
      ·rcases h.vCases with q4|⟨q4,j8,g7,g6,g8,g3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,q3,q1,q2,q0,q8,q4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,q8,q4,g3,ve]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,j0,j9,f4,g5⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q2,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.bi,h.cz,h.pay.pos,ez,kwz,y0,q7,q2,q4,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,y0,q7,q2,q0,q4,q9]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases step53 T (15) with q4|q4
       ·rcases splitGap53 h.modT (by decide) (3) with q9|q9
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j1|j1
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,kwz,y0,q7,q5,q2,j9,q9,j1]
         ·rcases step53 T (10) with j6|j6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,y0,q7,q5,q2,j9,q0,j1,j6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q7,q0,j1,j6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q4,q9]
       ·rcases splitGap53 h.modT (by decide) (3) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,q4,q9]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j1|j1
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,um,uk,ez,kwz,y0,q7,q9,j1]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q7,q0,q9,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j5⟩|⟨j7,j5⟩
  ·rcases h.fix with q3|⟨q3,q7,j4⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,j5,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,j7,j5,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,j7,j5,q3,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,j7,j5,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j5,q3,q7,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.so,h.cz,h.pay.pos,um,av,cm,hg,j7,j5,q3,q7,q5,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j7,j5,q3,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.so,h.cz,h.pay.pos,um,av,cm,hg,j7,j5,q3,q7,q5,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,j7,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o9:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w1:=h.bi;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,q3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,q3]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·rcases h.cash67 with q2|⟨q2,j0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,hg,hk,wax0,wax1,wax2,wax3,q3,q1,q2]
      ·rcases step53 k (20) with q0|q0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,um,hg,hk,wax0,wax1,wax2,wax3,q3,q2,q0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uv,av,hg,hk,wax0,wax1,wax2,wax3,q3,q1,j0,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,lmu,xmu,g0x0,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hk,hs,lmu,xmu,g0x0,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,xmu,g0x0,y,q1,q5,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,xmu,y,q1,q5,q2,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ur,ue,cm,hk,rv,xmu,y,q3,q1,q5,j0]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q3|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,ie,high.eq,g0x0,wax0,wax1,q3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q3|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax2,q3]
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·rcases h.uCases with q2|⟨q2,j0,j9,f4,g5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,q3,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q1,j0,j9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q1,q5,g2]
   ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2⟩|⟨q3,q7,j4,j2,f7⟩|⟨q3,q7,j4,j2,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5]
    ·rcases step53 p (373) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j4,j2,q1]
     ·rcases step53 b (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,j2,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,q1,q2]
    ·rcases h.vCases with q1|⟨q1,q5,j3,q6,g1,g2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j4,q1,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q7,j2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
