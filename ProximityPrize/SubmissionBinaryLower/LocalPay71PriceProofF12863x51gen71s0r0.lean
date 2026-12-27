import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x49gen71s0r13
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofF12863x51gen71s0r0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x51gen71s0r0 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:= pay71PriceProofF12863x49gen71s0r13 hp0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x51gen71s0r0
section ProofsReceiptF69N1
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
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q4]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,q6⟩|⟨q1,q5,j2,q6⟩|⟨q1,q5,j2,q6⟩|⟨q1,q5,j2,q6⟩|⟨q1,q5,j2,q6⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,t0,y0,q4,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q4,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q1,j2,q6,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ezr,erz,hz.hw,t0,y0,j2,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,q1,q6,q0,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q2,q3,j4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q3]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q8,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q0,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q1,q2,q3]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q0,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,j4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q1,q6,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q1,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q1,q2,q3]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q2,q0,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q6,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,j2,q2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,q1,j2,q6]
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
   rcases h.fix with q4|⟨q4,q9,j8⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,kz,kwz,y0,q4,q2]
     ·rcases h.neg hz with q0|⟨q0,q8⟩
      ·rcases h.vCases with q3|⟨q3,j4,f5,f3,f6,f1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,y0,q4,q1,q2,q3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q0,q3,f3,f1,ve]
      ·rcases h.vCases with q3|⟨q3,j4,f5,f3,f6,f1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,q4,q1,q2,q0,q8,q3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,q8,q3,f1,ve]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
    ·rcases h.uCases with q2|⟨q2,j0,f0,f7,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q2,q3]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with j1|j1
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.bi,h.cz,h.pay.pos,ez,kwz,y0,q9,q2,q3,j1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,y0,q9,q2,q0,q3,j1]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q0]
      ·rcases step53 T (15) with q3|q3
       ·rcases splitGap53 h.modT (by decide) (3) with j1|j1
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,kwz,y0,q9,q5,q2,f0,j1,j5]
         ·rcases step53 T (10) with f2|f2
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,y0,q9,q5,q2,f0,q0,j5,f2]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q9,q0,j5,f2]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q3,j1]
       ·rcases splitGap53 h.modT (by decide) (3) with j1|j1
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,q3,j1]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,um,uk,ez,kwz,y0,q9,j1,j5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q9,q0,j1,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j3⟩|⟨j6,j3⟩
  ·rcases h.fix with q4|⟨q4,q9,j8⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,j3,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,j6,j3,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,j6,j3,q4,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,j6,j3,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j3,q4,q9,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.so,h.cz,h.pay.pos,um,av,cm,hg,j6,j3,q4,q9,q5,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j6,j3,q4,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.so,h.cz,h.pay.pos,um,av,cm,hg,j6,j3,q4,q9,q5,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,j6,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,hL,hX,wax0,wax1,q4]
   ·rcases nu with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,wax3,q4]
   ·rcases nu with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,q4]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·rcases h.cash67 with q2|⟨q2,j0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,hg,hk,wax0,wax1,wax2,wax3,q4,q1,q2]
      ·rcases step53 k (20) with q0|q0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,um,hg,hk,wax0,wax1,wax2,wax3,q4,q2,q0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uv,av,hg,hk,wax0,wax1,wax2,wax3,q4,q1,j0,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,hk,q7,wax1,wax2,wax3,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,lmu,xmu,q7,y,q4]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hk,hs,lmu,xmu,q7,y,q4,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,xmu,q7,y,q1,q5,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,xmu,y,q1,q5,q2,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ur,ue,cm,hk,rv,xmu,y,q4,q1,q5,j0]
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
  rcases h.bucket hg with q7|⟨q7,j9⟩|⟨q7,j9⟩|⟨q7,j9⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,ie,high.eq,q7,wax0,wax1,q4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax2,q4]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q6,f9,f4⟩
     ·rcases h.uCases with q2|⟨q2,j0,f0,f7,f8⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,q7,wax0,wax1,wax2,q4,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q1,j0,f0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q1,q5,f4]
   ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j8,j7⟩|⟨q4,q9,j8,j7⟩|⟨q4,q9,j8,j7,g0⟩|⟨q4,q9,j8,j7,g0⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q5]
    ·rcases step53 p (373) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,q7,wax0,wax1,wax2,q4,q9,j8,j7,q1]
     ·rcases step53 b (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q4,j7,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q4,q1,q2]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q6,f9,f4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,q7,wax0,wax1,wax2,q4,q9,j7,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j8,q1,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q4,q9,j7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q4,q9,j7]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q7,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,q7,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,q7,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,q7,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsReceiptF69N1
