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
theorem pay71PriceProofF12863x162y0r3:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ue,yn,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases h.noGPay with q3|⟨q3,q6⟩|q3
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q3]
    ·linarith only[q1,q3]
    ·rcases h.zeros60 with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,f1,j6⟩|⟨q2,q9,f1,j6⟩|⟨q2,q9,f1,j6⟩|⟨q2,q9,f1,j6⟩|⟨q2,q9,f1,j6⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,t0,y0,q3,q9]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,ezr,erz,hz.hw,t0,y0,j6,q0]
      ·rcases step53 r (21) with q4|q4
       ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q5]
        ·linarith only[h.q.he.1,q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,ut,ez,erz,hz.hw,t0,y0,q1,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,f1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q9,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q9,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q1,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,t0,y0,q1,j6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,hz.hw,t0,y0,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q1,f1,j6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,hz.hw,t0,y0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,hz.hw,t0,y0,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q9,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q1,j0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,j6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q1,f1,j6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,av,ezr,erz,t0,y0,q1,j6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q9,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q1,j6,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q1,j6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q1,f1,j6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,t0,y0,q1,f1,j6]
     ·rcases h.vCases with q0|⟨q0,j0,f2,f7,g7,f6⟩
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q9,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q9,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q1,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,hz.hw,t0,y0,q1,j6,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q0,q5,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q9,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,ue,erz,hz.hw,t0,y0,q1,q0,j5,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,hz.hw,t0,y0,q1,q0,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0,q5,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q0,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q9,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q0,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,hz.hw,t0,y0,q1,q0,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0,q5,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q9,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,q4]
     ·rcases h.vCases with q0|⟨q0,j0,f2,f7,g7,f6⟩
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q9,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q9,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q1,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,hz.hw,t0,y0,q1,j6,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q0,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q9,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,ue,erz,hz.hw,t0,y0,q1,q0,j5,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,t0,y0,q1,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0,q5,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q9,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q0,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,hz.hw,t0,y0,q1,q0,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0,q5,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q1,j6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q0,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q1,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q9,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,t0,y0,j6,q0,j0,f6,ve,vr,q4]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.cz,h.pay.floor,ue,ezr,erz,az,hz.hw,t0,y0,q8,q6]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases h.neg hz with q3|⟨q3,q6⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[h.q.hv.1,ez,kwz,tf,q2]
     ·rcases h.vCases with q0|⟨q0,j0,f2,f7,g7,f6⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,q1,q0,q4]
       ·rcases h.zeros60 with ⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7,f5,f8⟩|⟨q5,j7,f5,f8⟩|⟨q5,j7,f5,f8⟩|⟨q5,j7,f5,f8⟩|⟨q5,j7,f5,f8⟩
        ·linarith only[q1,q5]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j3|j3
         ·rcases step53 w (0) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,y0,q1,q2,q0,q4,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ay,y0,q1,q2,q4,j7,j3,j9]
         ·rcases step53 w (0) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,y0,q1,q2,q0,q4,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,tf,y0,q1,j9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q1,q0,j7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q1,q0,j7,f5,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q1,q0,j7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q1,q0,j7,f5,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,ut,ez,tf,y0,q1,q0,j7,f5,f8]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q3,q0,f7,f6,ve]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,tf,q6,q2]
     ·rcases h.vCases with q0|⟨q0,j0,f2,f7,g7,f6⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,kwz,y0,q1,q3,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,kwz,y0,q1,q3,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (16) with q4|q4
       ·linarith only[tf,q6,q0,ve,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q6,q0,f6,ve,q4]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases h.uCases with q2|⟨q2,q9,f1,j6,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q1,q2,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,q8,q2,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,y0,q8,q2,q0,q4,q5]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q4|q4
       ·rcases step53 r (33) with q5|q5
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,uk,tf,y0,q8,q6,q2,f1,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,tf,y0,q8,q6,q2,f1,q5]
       ·rcases h.neg hz with q5|⟨q5,j7⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j3|j3
         ·linarith only[um,q4,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,uk,y0,q8,q0,q5,j3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,kwz,y0,q8,q6,f1,q0,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f0,j8⟩|⟨f0,j8⟩
  ·rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases hf with q3|q3
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.q.hK,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,lf,j8,q1,q3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,ie,f0,j8,q1,q3]
   ·rcases hf with q3|q3
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.floor,av,uk,cm,hg,ie,j8,q8,j4,q3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,f0,j8,q1,q8,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,hw,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,o5,un,av,hg,ie,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[t4,t6,h.q.hv.2,w4,w6,w1,o8,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,o5,un,av,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t6,h.q.hv.2,w4,w6,w1,o8,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,o5,un,av,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t6,h.q.hv.2,w4,w6,w1,o8,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,ur,ie,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[o9,t6,w4,w6,w1,o8,o5,un,av,cm,ie,hs,hX,lmu,xmu,g0x0,y,q1]
   ·rcases nearDiv53 nuq with q3|⟨q3,q6⟩
    ·linarith only[t6,w4,w6,w1,o8,o5,ut,uv,cm,ie,hs,lmu,xmu,g0x0,y,q1,q3]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o9,t6,w4,w6,w1,o8,ut,ur,ie,hs,rv,xmu,g0x0,y,q3,q6,q9]
     ·linarith only[o9,t6,w4,w6,w1,o8,ut,ur,ie,hs,rv,xmu,y,q3,q6,q2,q9]
     ·linarith only[t6,w4,w6,w1,o8,ut,ur,cm,ie,hs,rv,xmu,y,q1,q3,q6,q9]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
     ·rcases h.uCases with q2|⟨q2,q9,f1,j6,f9⟩
      ·rcases step53 a (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q1,q3,q2,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q3,q9,f1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,q3,q6,g2]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·linarith only[q1,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q8,j1,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,q1,q3,q2]
     ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j1,q3,q2,q9,g0]
    ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,q8,j1,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q3,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q1,q8,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,q1,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q8,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay71PriceProofF12863x158p0r5:Rules53 .f 128 ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩:=by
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
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,l0,x0,y0]
  ·rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,rb,ez,ezr,t0,y0,q1,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,j2,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,j2,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,j2,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,av,erz,t0,y0,q1,q7,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,j2,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,j2,q7]
    ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
     ·rcases h.noGPay with q0|⟨q0,j0⟩|q0
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
      ·linarith only[q1,q0]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q2,q5,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q2,j5,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q2,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,rb,t0,y0,q1,q7,q2,q9,g0,ve,vr]
    ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
     ·rcases h.noGPay with q0|⟨q0,j0⟩|q0
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
      ·linarith only[q1,q0]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,q1,q7,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q1,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q2,j5,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q2,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,t0,y0,q7,q2,q9,g0,ve,vr]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,ezr,erz,t0,y0,q6]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with q1|⟨q1,q8,j4,j1,f3,g6⟩
   ·rcases h.fix with q3|⟨q3,q6,j2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[h.q.hv.1,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q1,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,ut,y0,q1,q3,q2,q0]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·rcases h.uCases with q0|⟨q0,j0,f2,f7,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
       ·linarith only[h.q.hv.1,ez,kwz,tf,q4]
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·linarith only[q3,q0,q5]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ez,kwz,y0,q1,q0,q5,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,q1,q0,q4,q5,j3]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
       ·linarith only[h.q.hv.1,ez,kwz,tf,q4]
       ·rcases step53 T (15) with q5|q5
        ·rcases h.neg hz with j3|⟨j3,g9⟩
         ·rcases step53 T (10) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,tf,y0,q1,q9,q0,f2,q4,j9]
          ·rcases splitGap53 h.modT (by decide) (2) with f4|f4
           ·linarith only[um,j9,f4]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,y0,q1,q0,q4,j3,f4]
         ·rcases splitGap53 h.modT (by decide) (3) with j9|j9
          ·rcases splitMultiple53 hb0 (by decide) (-2) with f4|f4
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,um,kwz,y0,q1,q9,f2,j3,j9,f4]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,um,kwz,y0,q1,q9,f2,q4,j3,j9,f4]
          ·linarith only[q0,q5,j9]
        ·rcases splitGap53 h.modT (by decide) (3) with j3|j3
         ·linarith only[um,q5,j3]
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,kwz,y0,q1,j3,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q1,q4,j3,j9]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    rcases h.neg hz with q3|⟨q3,q6⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q1,j1,g6,ve,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,q1,g6,ve,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f0,j8⟩|⟨f0,j8⟩
  ·rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases hf with q3|q3
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,j8,q3,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,f0,j8,q1,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,f0,j8,q1,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,f0,j8,q1,q2]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j8,q1,q8,q2,q0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,f0,j8,q1,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,f0,j8,q1,q0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,f0,j8,q1,q8,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,f0,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.hv.1,h.q.ha,h.bi,w1,o8,o5,av,hg,hk,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.hv.1,h.q.ha,h.bi,w1,o8,o5,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.hv.1,h.q.ha,h.bi,w1,o8,o5,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t4,o9,t6,h.q.hs,w4,w6,w1,o8,o5,ur,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[o9,t6,h.q.ha,w4,w6,w1,o8,o5,av,ue,cm,ie,hk,lmu,xmu,g0x0,y,q1]
   ·rcases nearDiv53 nuq with q3|⟨q3,q6⟩
    ·linarith only[t6,w4,w6,w1,o8,um,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,q1,q3]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o9,t6,h.q.hs,w4,w6,w1,o8,o5,ur,hk,rv,xmu,g0x0,y,q3,q6,q9]
     ·linarith only[o9,t6,h.q.hs,w4,w6,w1,o8,o5,ur,hk,rv,xmu,y,q3,q6,q2,q9]
     ·linarith only[o9,t6,h.bi,w1,o8,ut,uk,ur,cm,ie,hk,rv,xmu,y,q3,q6,q9]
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
   ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,q1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.uCases with q3|⟨q3,q6,j2,q7,g1⟩
     ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
      ·rcases step53 a (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q1,q3,q2,q0]
       ·rcases step53 k (83) with q4|q4
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q1,q3,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,q3,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q6,j2]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·linarith only[q1,q3]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
      ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q2]
      ·rcases h.uCases with q0|⟨q0,j0,f2,f7,g7⟩
       ·rcases splitGap53 h.modT (by decide) (42) with q4|q4
        ·rcases step53 p (146) with q5|q5
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q0,q4,q5]
         ·rcases step53 k (106) with j3|j3
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,q2,q0,q4,j3]
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q2,q0,q4,j3]
        ·rcases step53 k (106) with q5|q5
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q2,q0,q5]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q2,q0,q5]
       ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,uv,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q0,f2,q4]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,q0,q4]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q8,j1,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,q1,j4,q3,q2]
     ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
      ·rcases step53 p (399) with q0|q0
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1,q3,q2,q0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q1,q8,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j1,q3,q2,q9,g0]
    ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q3,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay71PriceProofF12863x169y0r1:Rules53 .f 128 ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,rb,ez,t0,y0,q1,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,j2,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,t0,y0,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,t0,y0,q1,j2,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q2]
    ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
     ·linarith only[q1,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ez,ezr,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,q1,q7,j0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q1,q4,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,t0,y0,q1,j2,q7]
    ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
     ·linarith only[q1,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q1,q4,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,q1,q7,j0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,q1,q7,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q4]
    ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
     ·linarith only[q1,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ez,ezr,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,q1,q7,j0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,q1,q7,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,t0,y0,q1,q7,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,q1,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q1,q4]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,erz,az,t0,y0,q6]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
    ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hK,h.bi,h.cz,h.pay.pos,ut,ez,kwz,y0,q1,q2]
     ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,f2,f7⟩|⟨q0,j0,f2,f7⟩|⟨q0,j0,f2,f7⟩|⟨q0,j0,f2,f7⟩|⟨q0,j0,f2,f7⟩
      ·linarith only[q1,q0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·rcases h.vCases with q5|⟨q5,j7,f5,f8,y1,y2⟩
        ·rcases step53 w (0) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,y0,q1,q3,q2,q5,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,ay,ez,tf,y0,q1,j0,q4,j3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
         linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,y0,q3,q5,y2,ve]
       ·rcases step53 w (0) with q5|q5
        ·rcases h.vCases with j3|⟨j3,g9,y4,y5,y6,y8⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,y0,q1,q3,q2,q5,j3]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j3
          linarith only[ya,q4,g9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,q1,j0,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,q1,j0,f2,f7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,q1,j0,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,q1,j0,f2,f7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,q1,j0,f2,f7]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases h.uCases with q2|⟨q2,q9,f1,j6,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q1,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,kwz,y0,q2,q0,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,kwz,tf,y0,q8,q6,q2,f1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f0,j8⟩|⟨f0,j8⟩
  ·rcases hf with q1|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,lf,j8,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,f0,j8,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,ef,gr,her,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pos;have t1:=h.q.he.2;have t2:=h.q.hv.1;have t4:=h.q.hc;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t2,h.q.ha,w3,w6,w1,o8,ut,av,hg,hk,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[t4,t1,t2,w3,w6,w1,o8,um,ut,hg,ie,hk,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t2,h.q.ha,w3,w6,w1,o8,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t1,t2,w3,w6,w1,o8,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t2,h.q.ha,w3,w6,w1,o8,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t1,t2,w3,w6,w1,o8,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t4,t2,w3,w6,w1,o8,re,ut,ur,ue,hk,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[t1,t2,h.q.ha,w3,w6,w1,o8,h.pay.pole.1,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,q1]
   ·rcases nearDiv53 nuq with q3|⟨q3,q6⟩
    ·linarith only[t1,t2,w3,w6,w1,o8,um,ut,cm,ie,hk,lmu,xmu,g0x0,y,q1,q3]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[t2,w3,w6,w1,o8,re,ut,ur,ue,hk,hs,xmu,g0x0,y,q3,q6,q9]
     ·linarith only[t2,w3,w6,w1,o8,re,ut,ur,ue,hk,hs,xmu,y,q3,q6,q2,q9]
     ·linarith only[t2,w3,w6,w1,o8,re,ut,ur,ue,cm,hk,hs,xmu,y,q3,q6,q9]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.uCases with q3|⟨q3,q6,j2,q7,g1⟩
     ·rcases step53 a (0) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax0,wax1,wax2,q1,q3,q2]
      ·rcases step53 k (83) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q1,q3,q0]
       ·rcases h.vCases with q4|⟨q4,j5,g3,g8,y9,o0⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q1,q3,q2,q0,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q1,q3,q4,j5]
     ·rcases step53 r (91) with q2|q2
      ·rcases h.cash67 with q0|⟨q0,j0⟩
       ·linarith only[q6,q0]
       ·rcases step53 T (2) with q4|q4
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,um,hg,high.eq,wax0,wax1,wax2,j2,q2,j0,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,j2,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,g0x0,wax0,wax1,wax2,q6,q2]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·linarith only[q1,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6]
    ·rcases step53 p (373) with q3|q3
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j1,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,wax0,wax1,wax2,q1,j4,q3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q1,j4,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q8,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q8,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF2048L70x1529x1:Rules53 .f 2048 ⟨2400030000,2069770608,-2399970000,547530629,1427598617,-1975122225,-171906574,0,2400000020,10,38399087,259148029,-997262084,9990,69299856,25140336,21488322⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by norm_num[Level53] at lev;exact lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by have :=splitMultiple53 hb0 (by omega) (-1);omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,t0,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,un,av,hmin,ez,ezr,erz,hz.hw,t0,y0,q8]
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,un,av,hmin,ez,ezr,erz,hz.hw,t0,y0,q1,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,t0,y0,q1,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,erz,t0,y0,q3,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,t0,y0,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,hmin,ez,erz,t0,y0,q3,j2,q7]
    ·rcases step53 k (579) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,t0,y0,q7,q2]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,y0,q1,q7,q2,q0]
      ·rcases step53 k (584) with q4|q4
       ·rcases step53 p (8209) with q5|q5
        ·rcases step53 e (0) with j3|j3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,t0,y0,q7,q0,q4,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,t0,y0,q3,q7,q0,q4,q5,j3]
        ·rcases splitMultiple53 h.hd (by decide) (129) with j3|j3
         ·rcases step53 k (583) with j9|j9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q7,q0,j9]
          ·rcases step53 w (-67) with f4|f4
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,y0,q7,q4,q5,j3,f4]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,y0,q7,q5,j3,j9,f4]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q7,q4,j3]
       ·rcases splitMultiple53 hwke (by decide) (258) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,q1,q7,q4,q5]
        ·rcases splitMultiple53 h4 (by decide) (129) with j3|j3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q1,q7,q4,q5,j3]
         ·rcases step53 k (588) with j9|j9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q7,j3,j9]
          ·rcases splitMultiple53 h.hd (by decide) (130) with f4|f4
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,y0,q1,q7,j9,f4]
           ·rcases step53 k (593) with g5|g5
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q7,f4,g5]
            ·rcases splitMultiple53 h.hd (by decide) (131) with d10x0|d10x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,y0,q1,q7,g5,d10x0]
             ·rcases step53 k (597) with d11x0|d11x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q7,d10x0,d11x0]
              ·rcases splitMultiple53 h.hd (by decide) (132) with d12x0|d12x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,y0,q1,q7,d11x0,d12x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q1,q7,d12x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,t0,y0,q1,q7]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with q1|⟨q1,q8,j4,j1,f3,g6⟩
   ·rcases h.fix with q3|⟨q3,q6,j2⟩
    ·rcases splitMultiple53 hwke (by decide) (-1) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,hmin,tf,y0,q1,q3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,av,uk,hmin,ez,kwz,tf,y0,q1,q3,j2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,kz,kwz,tf,y0,q1,g6,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by norm_num[Level53] at lev;exact lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f0,j8⟩|⟨f0,j8⟩
  ·rcases hf with q1|q1
   ·rcases more (by omega) with imp|imp <;> linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,q1,imp,h.q.hs,h.q.hH,f0,j8,ef,gr,her,lf,ie,hw,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.b0,h.q.hK,h.limit,h.pay.floor,h.oddLimit,re,un,um,ut,uv,av,uk,ur,ue,cm,rb]
   ·rcases more (by omega) with imp|imp <;> linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,j8,q1,imp,h.q.hs,h.q.hH,f0,j8,ef,gr,her,lf,ie,hw,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.b0,h.q.hK,h.limit,h.pay.floor,h.oddLimit,re,un,um,ut,uv,av,uk,ur,ue,cm,rb]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,her,f0,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by norm_num[Level53] at lev;exact lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t1:=h.q.he.2;have t2:=h.q.hv.1;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,wax0,wax1,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hL,xmu,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,xmu,wax0,wax1,wax3,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,wax0,wax3,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q1]
   ·rcases h.vCases with q1|⟨q1,q8,j4,j1,f3,g6⟩
    ·rcases step53 w (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,ut,ue,hmin,hk,g0x0,wax0,wax1,wax2,q1,q3]
     ·rcases h.uCases with q2|⟨q2,q9,f1,j6,f9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hmin,hk,hs,g0x0,wax0,wax1,wax2,q3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hmin,hk,g0x0,wax0,wax1,wax2,q1,q2,q9]
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,g0x0,wax0,wax1,wax2,q1,g6,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,cm,hmin,hs,lmu,xmu,g0x0,y,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hmin,hk,rv,lmu,xmu,g0x0,y,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by norm_num[Level53] at lev;exact lev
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-716) with q1|q1
    ·rcases splitMultiple53 hkpe (by decide) (282) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,q1,q3]
     ·rcases splitMultiple53 htri (by decide) (718) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3,q2]
      ·rcases splitMultiple53 h.hd (by decide) (128) with q0|q0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,g0x0,wax0,wax1,q2,q0]
       ·rcases splitMultiple53 hgap (by decide) (103) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,q0,q4]
        ·rcases splitMultiple53 hkpe (by decide) (285) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,q4,q5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,la,high.eq,wax0,wax1,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
    ·rcases splitGap53 h.modT (by decide) (152) with q3|q3
     ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q8,q3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,f9]
     ·rcases splitMultiple53 hrp (by decide) (-344) with q2|q2
      ·rcases splitMultiple53 hkpe (by decide) (429) with q0|q0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,q2,q0]
       ·rcases splitMultiple53 hgap (by decide) (344) with q4|q4
        ·rcases h.vCases with q5|⟨q5,j7,f5,f8,y1,y2⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q8,q0,q4,q5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,q3,y1]
        ·rcases splitMultiple53 hwke (by decide) (2237) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,q4,q5]
         ·rcases splitMultiple53 h.hd (by decide) (129) with j3|j3
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,g0x0,wax0,q4,q5,j3]
          ·rcases splitMultiple53 hkpe (by decide) (433) with j9|j9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,j3,j9]
           ·rcases splitMultiple53 hgap (by decide) (347) with f4|f4
            ·rcases h.vCases with g5|⟨g5,o1,o2,o3,y3,o4⟩
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q8,j9,f4,g5]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,q3,y3]
            ·rcases splitMultiple53 hkpe (by decide) (434) with g5|g5
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,f4,g5]
             ·rcases splitMultiple53 hrp (by decide) (-349) with d10x0|d10x0
              ·rcases splitMultiple53 hwke (by decide) (2263) with d11x0|d11x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d10x0,d11x0]
               ·rcases splitGap53 h.modT (by decide) (155) with d12x0|d12x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q8,d10x0,d12x0]
                ·rcases splitMultiple53 hkpe (by decide) (437) with d13x0|d13x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d12x0,d13x0]
                 ·rcases splitGap53 h.q.hp (by decide) (699) with d14x0|d14x0
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,hg,lm,high.eq,high.w2,wax0,wax1,wax2,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 hwke (by decide) (2276) with d15x0|d15x0
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q8,d14x0,d15x0]
                   ·rcases splitMultiple53 hkpe (by decide) (438) with d16x0|d16x0
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q8,d15x0,d16x0]
                    ·rcases splitMultiple53 hgap (by decide) (351) with d17x0|d17x0
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q8,d16x0,d17x0]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q8,d17x0]
              ·rcases h.vCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4,d11x5⟩
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q8,g5,d10x0,d11x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,q3,d11x4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,j4,j1]
    ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j4,q3,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay72PriceProofF12863x215tr0:Rules53 .f 128 ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,un,uv,rb,ez,ezr,t0,y0,q1,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,q1,j2,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q1,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,q1,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,j2,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q2,j0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,j2,q7,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,av,ezr,erz,t0,y0,q1,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,ezr,erz,t0,y0,q1,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,t0,y0,j2,q7]
    ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
     ·rcases h.noGPay with q0|⟨q0,j0⟩|q0
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
      ·linarith only[q1,q0]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q4,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q2,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ue,erz,t0,y0,q1,q7,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q2,q5]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
        ·linarith only[q1,q5]
        ·linarith only[q6,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ue,erz,t0,y0,q1,q2,j5,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q1,q2,j7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ue,erz,t0,y0,q1,q7,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q1,q2,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q1,q2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ue,erz,t0,y0,q1,q7,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q1,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,t0,y0,q1,q2,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,t0,y0,q7,q2,q9,g0,ve,vr]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ez,ezr,erz,t0,y0,q1,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ez,ezr,erz,t0,y0,q1,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ez,ezr,erz,t0,y0,q1,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,erz,t0,y0,q6]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with q1|⟨q1,q8,j4,j1,f3,g6⟩
   ·rcases h.fix with q3|⟨q3,q6,j2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[h.q.hv.1,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.bi,h.cz,h.pay.pos,ut,ez,kwz,y0,q1,q3,q0]
      ·rcases h.zeros60 with ⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5,g3,g8⟩|⟨q4,j5,g3,g8⟩|⟨q4,j5,g3,g8⟩|⟨q4,j5,g3,g8⟩|⟨q4,j5,g3,g8⟩
       ·linarith only[q3,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·rcases step53 w (0) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,y0,q1,q3,q2,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.so,h.cz,h.pay.pos,ut,ay,ez,y0,q1,q3,q2,j5,q5,j3]
        ·rcases step53 w (0) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q1,q3,q2,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q3,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,tf,y0,q1,q3,j5,g3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q1,q3,j5,g3,g8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,tf,y0,q1,q3,j5,g3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q1,q3,j5,g3,g8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q1,q3,j5,g3,g8]
    ·rcases h.uCases with q2|⟨q2,q9,f1,j6,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q3,q2,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ez,kwz,y0,q1,q2,q4,q5]
        ·rcases step53 w (0) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,y0,q1,q2,q0,q4,q5,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ez,tf,y0,q2,q4,j3]
     ·rcases h.cash67 with q0|⟨q0,j0⟩
      ·linarith only[q3,q0]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
       ·linarith only[h.q.hv.1,ez,kwz,tf,q4]
       ·rcases step53 T (15) with q5|q5
        ·rcases splitGap53 h.modT (by decide) (3) with j3|j3
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,kwz,y0,q1,q2,f1,j0,j3,j9]
          ·rcases step53 T (10) with f4|f4
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,y0,q1,q2,f1,j0,q4,j9,f4]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q1,q4,j9,f4]
         ·linarith only[q2,q5,j3]
        ·rcases splitGap53 h.modT (by decide) (3) with j3|j3
         ·linarith only[um,q5,j3]
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,um,uk,ez,kwz,y0,q1,j3,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q1,q4,j3,j9]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    rcases h.neg hz with q3|⟨q3,q6⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q1,j1,g6,ve,q3]
    ·rcases splitGap53 h.q.hp (by decide) (16) with q2|q2
     ·linarith only[tf,q1,ve,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q1,g6,ve,q6,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f0,j8⟩|⟨f0,j8⟩
  ·rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases hf with q3|q3
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,j8,q3,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,f0,j8,q1,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,f0,j8,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,f0,j8,q1,q2]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j8,q1,q8,q2,q0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,f0,j8,q1,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,f0,j8,q1,q8,q0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,f0,j8,q1,q8,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,f0,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hk,hL,hX,wax0,wax1,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t4,o9,t6,w6,w1,o8,ut,uk,ur,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[o9,t6,h.q.ha,w4,w6,w1,o8,o5,av,ur,cm,ie,hs,lmu,xmu,g0x0,y,q1]
   ·rcases nearDiv53 nuq with q3|⟨q3,q6⟩
    ·linarith only[t6,w4,w6,w1,o8,um,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,q1,q3]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o9,t6,w6,w1,o8,ut,uk,ur,ie,hk,rv,xmu,g0x0,y,q3,q6,q9]
     ·linarith only[o9,t6,w6,w1,o8,ut,uk,ur,ie,hk,rv,xmu,y,q3,q6,q2,q9]
     ·linarith only[o9,t6,w6,w1,o8,ut,uk,ur,cm,ie,hk,rv,xmu,y,q1,q3,q9]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
    ·rcases step53 k (69) with q3|q3
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3]
     ·rcases step53 i (0) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q1,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,hg,ie,high.eq,wax0,wax1,q3,q2]
    ·rcases h.uCases with q3|⟨q3,q6,j2,q7,g1⟩
     ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,f1,j6⟩|⟨q2,q9,f1,j6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·linarith only[q3,q2,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,q1,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,q1,q3,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q3,q9]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,f1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q6,j2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
     ·rcases h.uCases with q2|⟨q2,q9,f1,j6,f9⟩
      ·rcases step53 a (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q1,q3,q2,q0]
       ·rcases step53 k (83) with q4|q4
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q1,q2,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q3,q2,q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q3,q9,f1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,q3,q6,g2]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·linarith only[q1,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q8,j1,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hg,lm,high.w2,wax0,wax1,wax2,q1,j4,q3,q2]
     ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
      ·rcases step53 p (399) with q0|q0
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1,q3,q2,q0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q1,q8,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j1,q3,q2,q9,g0]
    ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,q8,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1,q3,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q3,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay71PriceProofF12863x181:Rules53 .f 256 ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩:=by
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
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,kwz,l0,y0]
  ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q1]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,un,ezr,az,hz.hw,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ezr,erz,az,hz.hw,t0,y0,q1,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,t0,y0,q1,q3,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,j2,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,t0,y0,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,j2,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,t0,y0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,t0,y0,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q7,q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,t0,y0,q3,q7,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,q3,j2,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,q3,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,q7,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,t0,y0,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,q7,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.neg hz with q1|⟨q1,q8⟩
   ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,tf,y0,q1,q3]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q1,q3,q7,g2,ve]
   ·rcases h.fix with q3|⟨q3,q6,j2⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,ez,tf,y0,q1,q8,q3]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.pay.pos,um,av,kwz,tf,y0,q1,q8,q6,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f0,j8⟩|⟨f0,j8⟩
  ·rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases hf with q3|q3
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,j8,q1,q3,q2]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,f0,j8,q1,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,f0,j8,q1,q2]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,f0,j8,q1,q2]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j8,q1,q8,q2,q0]
      ·linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,f0,j8,q1,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,f0,j8,q1,q8,q0]
      ·linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,f0,j8,q1,q8,q0]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,gr,f0,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,av,hg,ie,hk,hL,wax0,wax1,q1]
    ·linarith only[t4,t6,w4,w6,w1,o8,um,ut,uv,hg,ie,hk,hL,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,av,hg,ie,hk,wax0,wax1,wax3,q1]
    ·linarith only[t4,t6,w4,w6,w1,o8,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,av,hg,ie,hk,wax0,wax1,wax3,q1]
    ·rcases step53 k (42) with q3|q3
     ·linarith only[t4,h.q.hv.1,w4,w1,o8,um,ut,hg,ie,hk,hs,wax0,wax1,wax3,q1,q3]
     ·rcases h.fix with q2|⟨q2,q9,f1⟩
      ·linarith only[t4,t6,w4,w6,w1,o8,ut,uv,hg,ie,hk,wax0,wax1,wax3,q1,q2]
      ·rcases h.cash67 with q0|⟨q0,j0⟩
       ·linarith only[q2,q0]
       ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
        ·linarith only[t4,o9,t6,w4,w1,um,av,hk,g0x0,wax0,wax1,wax3,q1,q3,q9,j0,q4]
        ·linarith only[t4,o9,w4,w1,o8,um,hg,ie,hk,wax0,wax1,wax3,q1,q3,q9,q4]
   ·linarith only[t4,t6,w4,w1,o8,o5,un,ur,ue,ie,hk,hs,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[o9,t6,h.q.ha,w4,w6,w1,o8,o5,av,ur,cm,ie,hs,lmu,g0x0,y,q1]
   ·rcases nearDiv53 nuq with q3|⟨q3,q6⟩
    ·linarith only[o9,t6,w4,w6,w1,o8,ut,uv,cm,ie,hk,lmu,g0x0,y,q1,q3]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[t6,w4,w1,o8,o5,un,ur,ue,ie,hk,hs,g0x0,y,q3,q6,q9]
     ·linarith only[t6,w4,w1,o8,o5,un,ur,ue,ie,hk,hs,y,q3,q6,q2,q9]
     ·linarith only[o9,t6,w4,w1,o8,o5,ur,cm,ie,hk,hs,rv,y,q1,q3,q9]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (114) with q3|q3
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q3]
    ·rcases h.uCases with q3|⟨q3,q6,j2,q7,g1⟩
     ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q1,q3,q2,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q3,q2,q0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with q0|q0
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q9,j6,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,q3,q2,q9,q0]
     ·rcases step53 k (141) with q2|q2
      ·rcases step53 e (0) with q0|q0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,j2,q2,q0]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q6,j2,q2,q0]
      ·rcases h.fix with q0|⟨q0,j0,f2⟩
       ·linarith only[q6,q0]
       ·rcases h.cash67 with q4|⟨q4,j5⟩
        ·linarith only[q6,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax1,j2,q2,j0,j5]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax2,q1]
    ·rcases h.uCases with q3|⟨q3,q6,j2,q7,g1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,q1,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,q6,j2]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·linarith only[q1,q3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
     ·rcases step53 r (170) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q8,q2]
      ·rcases h.vCases with q0|⟨q0,j0,f2,f7,g7,f6⟩
       ·rcases step53 p (798) with q4|q4
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q8,j1,q3,q4]
        ·rcases step53 k (213) with q5|q5
         ·linarith only[h.q.hc,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q3,q2,q0,q4,q5]
         ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.cz,ut,high.eq,g0x0,wax1,wax2,q1,j1,q3,q2,q0,q5]
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q3,q0,j0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1,q3]
    ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
     ·rcases step53 i (0) with q2|q2
      ·rcases step53 k (213) with q0|q0
       ·linarith only[lm,high.eq,g0x0,wax0,q8,q3,q2,q0]
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,ut,hg,high.eq,wax0,wax1,wax2,q1,j4,j1,q3,q0]
      ·linarith only[h.q.he.2,q8,q3,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q3,q6]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x361:Rules53 .f 512 ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,erz,kwz,t0,l0,x0,y0]
  ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q1]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩|⟨q3,q6,j2,q7⟩
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,av,ezr,erz,az,t0,y0,q1,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,t0,y0,q1,q3,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,j2,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.floor,ut,ez,erz,t0,y0,q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,t0,y0,q3,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,j2,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q7,q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,t0,y0,q3,j2,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,erz,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,t0,y0,q3,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,t0,y0,q2,q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q3,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ez,ezr,hz.hw,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q9,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·linarith only[q3,q0]
      ·linarith only[q6,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,t0,y0,q7,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q2,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q3,q0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q3,q7,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q3,q0]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with q1|⟨q1,q8,j4⟩
   ·rcases h.neg hz with q3|⟨q3,q6⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
     ·linarith only[h.q.hv.1,ez,kwz,tf,q2]
     ·rcases h.vCases with q0|⟨q0,j0,f2,f7,g7,f6⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q1,q0,q4]
       ·rcases h.zeros60 with ⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7,f5,f8⟩|⟨q5,j7,f5,f8⟩|⟨q5,j7,f5,f8⟩|⟨q5,j7,f5,f8⟩|⟨q5,j7,f5,f8⟩
        ·linarith only[q1,q5]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j3|j3
         ·rcases step53 r (128) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.cz,h.pay.pos,ut,tf,y0,q1,q3,q2,q0,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,ay,ez,y0,q1,q0,q4,j7,j3,j9]
         ·rcases step53 w (0) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,y0,q1,q2,q0,q4,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q1,j9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q1,j7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,ut,ez,tf,y0,q1,q0,j7,f5,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q1,j7,f5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,ez,tf,y0,q1,j7,f5,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,ut,ez,tf,y0,q1,j7,f5,f8]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q3,q0,f7,f6,ve]
    ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,tf,q6,q2]
     ·rcases h.vCases with q0|⟨q0,j0,f2,f7,g7,f6⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pos,ut,ez,kwz,y0,q1,q3,q0,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,kwz,y0,q1,q3,q2,q0,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (64) with q4|q4
       ·linarith only[tf,q6,q0,ve,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q6,q0,f6,ve,q4]
   ·rcases h.cash67 with q3|⟨q3,q6⟩
    ·linarith only[q1,q3]
    ·rcases h.uCases with q2|⟨q2,q9,f1,j6,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·linarith only[q1,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,q8,q2,q0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
      ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q4|q4
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,tf,y0,q8,q6,q2,f1,q4]
       ·rcases h.neg hz with q5|⟨q5,j7⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j3|j3
         ·linarith only[um,q4,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,uk,y0,q8,q0,q5,j3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,kwz,y0,q8,q6,f1,q0,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f0,j8⟩|⟨f0,j8⟩
  ·rcases hf with q1|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,ie,j8,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,f0,j8,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,hw,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,o9,t6,h.q.ha,w4,w6,w1,o8,o5,un,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,o9,t6,w4,w6,w1,o8,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t4,o9,t6,w1,o8,ut,uk,ur,ie,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[o9,t6,h.q.ha,w4,w6,w1,o8,o5,un,av,cm,hs,hX,lmu,xmu,g0x0,y,q1]
   ·rcases nearDiv53 nuq with q3|⟨q3,q6⟩
    ·linarith only[o9,t6,w4,w6,w1,o8,ut,uv,cm,ie,hs,lmu,xmu,g0x0,y,q1,q3]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o9,t6,w1,o8,ut,uk,ur,ie,hs,rv,xmu,g0x0,y,q3,q6,q9]
     ·linarith only[o9,t6,w1,o8,ut,uk,ur,ie,hs,rv,xmu,y,q3,q6,q2,q9]
     ·linarith only[o9,t6,w1,o8,ut,uk,ur,ie,hs,rv,xmu,y,q1,q3,q2,q9]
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
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (178) with q3|q3
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q3]
    ·rcases h.uCases with q3|⟨q3,q6,j2,q7,g1⟩
     ·rcases h.vCases with q2|⟨q2,q9,f1,j6,f9,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q1,q3,q2,q0]
       ·rcases step53 w (666) with q4|q4
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q3,q2,q0,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q3,q4]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q9,j6,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q3,q2,q9,q0]
     ·rcases step53 k (333) with q2|q2
      ·rcases step53 e (0) with q0|q0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,j2,q2,q0]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q6,j2,q2,q0]
      ·rcases h.fix with q0|⟨q0,j0,f2⟩
       ·linarith only[q6,q0]
       ·rcases h.cash67 with q4|⟨q4,j5⟩
        ·linarith only[q6,q4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax1,wax2,j2,q2,j0,j5]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·linarith only[q1,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q3|q3
     ·rcases step53 p (1653) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q8,j1,q3,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,hg,ie,lm,high.eq,high.w2,wax0,wax1,wax2,q1,q3,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1,q3]
    ·rcases h.vCases with q3|⟨q3,q6,j2,q7,g1,g2⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,q8,j1,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q3,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q8,j1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1⟩|⟨q1,q8,j4,j1,f3⟩|⟨q1,q8,j4,j1,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q1,q8,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q1,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q8,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q8,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q1|⟨q1,q8⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,la,high.eq,g0x0,g0x1,y,q1,q8]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
